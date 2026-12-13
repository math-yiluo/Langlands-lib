import Langlands.Algebra.PTorsionHopf.LocalFrobeniusSplitting
import Mathlib.Algebra.Ring.MinimalAxioms

/-! # Symmetric cocycles for an augmentation -/

noncomputable section

namespace Langlands.Algebra.PTorsionHopf

/-- A normalized symmetric Hochschild cocycle with scalar coefficients acted
on through the counit. -/
structure AugmentationCocycle (k A : Type*) [Field k] [CommRing A] [Bialgebra k A] where
  form : A →ₗ[k] A →ₗ[k] k
  normalized : ∀ a, form 1 a = 0
  symmetric : ∀ a b, form a b = form b a
  cocycle : ∀ a b c, form (a * b) c + Bialgebra.counitAlgHom k A c * form a b =
    form a (b * c) + Bialgebra.counitAlgHom k A a * form b c

namespace AugmentationCocycle

variable {k A : Type*} [Field k] [CommRing A] [Bialgebra k A] (C : AugmentationCocycle k A)
local notation "ε" => Bialgebra.counitAlgHom k A

/-- The extension of the augmented algebra by a square-zero scalar ideal
with multiplication given by the cocycle. -/
def Extension (_C : AugmentationCocycle k A) := A × k

namespace Extension

instance : Zero C.Extension := ⟨(0, 0)⟩
instance : One C.Extension := ⟨(1, 0)⟩
instance : Add C.Extension := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
instance : Neg C.Extension := ⟨fun x => (-x.1, -x.2)⟩
instance : Mul C.Extension := ⟨fun x y =>
  (x.1 * y.1, ε x.1 * y.2 + ε y.1 * x.2 + C.form x.1 y.1)⟩

variable {C}

@[simp] theorem fst_mul (x y : C.Extension) : (x * y).1 = x.1 * y.1 := rfl
@[simp] theorem snd_mul (x y : C.Extension) :
    (x * y).2 = ε x.1 * y.2 + ε y.1 * x.2 + C.form x.1 y.1 := rfl
@[simp] theorem fst_add (x y : C.Extension) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem snd_add (x y : C.Extension) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem fst_one : (1 : C.Extension).1 = 1 := rfl
@[simp] theorem snd_one : (1 : C.Extension).2 = 0 := rfl

variable (C)

instance : CommRing C.Extension := by
  refine CommRing.ofMinimalAxioms ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c
    exact Prod.ext (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
  · intro a
    exact Prod.ext (zero_add a.1) (zero_add a.2)
  · intro a
    exact Prod.ext (neg_add_cancel a.1) (neg_add_cancel a.2)
  · intro a b c
    refine Prod.ext (mul_assoc a.1 b.1 c.1) ?_
    simp only [fst_mul, snd_mul, map_mul]
    linear_combination C.cocycle a.1 b.1 c.1
  · intro a b
    refine Prod.ext (mul_comm a.1 b.1) ?_
    rw [snd_mul, snd_mul, add_comm (_ * _), C.symmetric]
  · intro a
    refine Prod.ext (one_mul a.1) ?_
    simp [C.normalized]
  · intro a b c
    refine Prod.ext (mul_add a.1 b.1 c.1) ?_
    simp only [snd_mul, fst_add, snd_add, map_add]
    ring

private theorem scalar_form (a : k) (x : A) : C.form (algebraMap k A a) x = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, C.normalized, smul_zero]

private def scalars : k →+* C.Extension where
  toFun a := (algebraMap k A a, 0)
  map_zero' := Prod.ext (map_zero _) rfl
  map_one' := Prod.ext (map_one _) rfl
  map_add' a b := Prod.ext (map_add _ a b) (zero_add _).symm
  map_mul' a b := by
    refine Prod.ext (map_mul _ a b) ?_
    change (0 : k) = ε _ * 0 + ε _ * 0 + C.form (algebraMap k A a) (algebraMap k A b)
    simp [scalar_form]

instance : Algebra k C.Extension := (scalars C).toAlgebra

variable {C}

@[simp] theorem fst_smul (t : k) (x : C.Extension) : (t • x).1 = t • x.1 :=
  (Algebra.smul_def _ _).symm

@[simp] theorem snd_smul (t : k) (x : C.Extension) : (t • x).2 = t * x.2 := by
  change ε (algebraMap k A t) * x.2 + ε x.1 * 0 + C.form (algebraMap k A t) x.1 = _
  simp [scalar_form]

end Extension

/-- Quotient by the square-zero scalar ideal. -/
def projection : C.Extension →ₐ[k] A where
  toFun x := x.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable (p : ℕ) [Fact p.Prime]

private theorem reflect_pow_zero
    (hp : ∀ a : A, a ^ p = 0 → C.form (a ^ (p - 1)) a = 0)
    (z : C.Extension) (hz : C.projection z ^ p = 0) : z ^ p = 0 := by
  have hfst (n : ℕ) : (z ^ n).1 = z.1 ^ n := map_pow C.projection z n
  change z.1 ^ p = 0 at hz
  have he : ε z.1 = 0 := eq_zero_of_pow_eq_zero (n := p) (by rw [← map_pow, hz, map_zero])
  have hp' := (Fact.out : p.Prime).one_lt
  have hpos : p - 1 ≠ 0 := by omega
  refine Prod.ext ((hfst p).trans hz) ?_
  change (z ^ p).2 = (0 : k)
  rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ, Extension.snd_mul,
    hfst, map_pow, he, zero_pow hpos, hp _ hz, zero_mul, zero_mul, add_zero, add_zero]

/-- For a finite local bialgebra over a perfect field, the obstruction to
splitting the scalar extension vanishes if its cocycle vanishes on the
indicated pairs of powers of elements killed by Frobenius. -/
theorem exists_coboundary [CharP k p] [PerfectRing k p] [Module.Finite k A]
    (hnil : ∀ a, ε a = 0 → IsNilpotent a)
    (hp : ∀ a : A, a ^ p = 0 → C.form (a ^ (p - 1)) a = 0) :
    ∃ l : A →ₗ[k] k, ∀ a b, l (a * b) = ε a * l b + ε b * l a + C.form a b := by
  let : Nontrivial C.Extension := ⟨⟨(0, 0), (0, 1), fun h =>
    zero_ne_one (congrArg Prod.snd h)⟩⟩
  let : CharP C.Extension p :=
    charP_of_injective_algebraMap (algebraMap k C.Extension).injective p
  obtain ⟨s, hs⟩ := localFrobeniusSection p C.projection hnil
    (fun a => ⟨(a, 0), rfl⟩) (C.reflect_pow_zero p hp)
  change ∀ a, (s a).1 = a at hs
  refine ⟨{ toFun := fun a => (s a).2
            map_add' := fun a b => by rw [map_add, Extension.snd_add]
            map_smul' := fun t a => by rw [map_smul, Extension.snd_smul]; rfl }, ?_⟩
  intro a b
  change (s (a * b)).2 = ε a * (s b).2 + ε b * (s a).2 + C.form a b
  rw [map_mul, Extension.snd_mul, hs, hs]

end AugmentationCocycle

end Langlands.Algebra.PTorsionHopf
