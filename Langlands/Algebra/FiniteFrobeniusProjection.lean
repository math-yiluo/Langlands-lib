import Langlands.Algebra.WittSemilinearRange
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Noetherian.Nilpotent

/-! # The stable Frobenius projection on finite algebras -/

noncomputable section

namespace Langlands.FiniteFrobenius

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- An element admitting roots of every prime power order. -/
def HasRoots (x : R) : Prop := ∀ n : ℕ, ∃ y, y ^ (p ^ n) = x

variable {p}

omit [Fact p.Prime] in
theorem HasRoots.map {x : R} (h : HasRoots p x) (f : R →+* S) : HasRoots p (f x) := by
  intro n
  obtain ⟨y,rfl⟩ := h n
  exact ⟨f y, map_pow f y _ |>.symm⟩

omit [Fact p.Prime] in
theorem HasRoots.mul {x y : R} (h : HasRoots p x) (h' : HasRoots p y) :
    HasRoots p (x*y) := by
  intro n
  obtain ⟨a,rfl⟩ := h n
  obtain ⟨b,rfl⟩ := h' n
  exact ⟨a*b, mul_pow _ _ _⟩

variable [CharP R p]

theorem HasRoots.add {x y : R} (h : HasRoots p x) (h' : HasRoots p y) :
    HasRoots p (x+y) := by
  intro n
  obtain ⟨a,rfl⟩ := h n
  obtain ⟨b,rfl⟩ := h' n
  exact ⟨a+b, map_add (iterateFrobenius R p n) _ _⟩

theorem HasRoots.eq [IsNoetherianRing R] {x y : R} (h : HasRoots p x) (h' : HasRoots p y)
    (he : Ideal.Quotient.mk (nilradical R) x = Ideal.Quotient.mk (nilradical R) y) : x = y := by
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical R
  obtain ⟨a,rfl⟩ := h n
  obtain ⟨b,rfl⟩ := h' n
  have hm : a-b ∈ nilradical R := by
    rw [Ideal.Quotient.eq, ← iterateFrobenius_def, ← iterateFrobenius_def, ← map_sub (iterateFrobenius R p n) a b] at he
    obtain ⟨m, hm⟩ := (show IsNilpotent ((a-b) ^ p ^ n) from he)
    exact show IsNilpotent (a-b) from ⟨p ^ n * m, by rw [pow_mul, hm]⟩
  have hle : n ≤ p ^ n :=
    n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  have hz := Ideal.pow_le_pow_right (I := nilradical R) hle (Ideal.pow_mem_pow hm (p ^ n))
  rw [hn] at hz
  exact sub_eq_zero.mp ((map_sub (iterateFrobenius R p n) a b).symm.trans hz)

variable (p) (k A : Type*) [Field k] [CharP k p] [PerfectRing k p] [CommRing A]

private theorem hasRoots_field (x : k) : HasRoots p x := by
  intro n
  have hs : Function.Surjective (frobenius k p) := (frobeniusEquiv k p).surjective
  change ∃ y, iterateFrobenius k p n y = x
  rw [coe_iterateFrobenius]
  exact hs.iterate n x

section Algebra

variable [Algebra k A] [Module.Finite k A] [CharP A p]

local notation "π" => Ideal.Quotient.mk (nilradical A)

include k in
private theorem exists_rooted (x : A) : ∃ y, HasRoots p y ∧ π y = π x := by
  have : RingHomSurjective (frobenius k p) := ⟨(frobeniusEquiv k p).surjective⟩
  let F := LinearMap.frobenius k A p
  obtain ⟨n,P,hP,hn⟩ := WittSemilinear.exists_stable F
  obtain ⟨y,hy,hd⟩ := hn x
  refine ⟨y, ?_, ?_⟩
  · intro m
    have hl (z : A) (hz : z ∈ P) : ∃ a ∈ P, F^[m] a = z := by
      induction m generalizing z with
      | zero => exact ⟨z,hz,rfl⟩
      | succ m ih =>
        rw [← hP] at hz
        obtain ⟨t,ht,rfl⟩ := Submodule.mem_map.mp hz
        obtain ⟨a,ha,rfl⟩ := ih t ht
        exact ⟨a, ha, Function.iterate_succ_apply' F m a⟩
    obtain ⟨a,_,he⟩ := hl y hy
    exact ⟨a, (congrFun (coe_iterateFrobenius A p m) a).trans he⟩
  · symm
    rw [Ideal.Quotient.eq]
    exact show IsNilpotent (x-y) from
      ⟨p^n, (congrFun (coe_iterateFrobenius A p n) _).trans hd⟩

/-- The canonical lift of a residue class modulo nilpotents to the stable image of Frobenius. -/
def projection : A →ₐ[k] A := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  let f := fun x => (exists_rooted p k A x).choose
  have h (x : A) : HasRoots p (f x) := (exists_rooted p k A x).choose_spec.1
  have he (x : A) : π (f x) = π x := (exists_rooted p k A x).choose_spec.2
  refine { toFun := f
           map_one' := (h 1).eq (fun n => ⟨1,one_pow _⟩) (he _)
           map_zero' := (h 0).eq (fun n => ⟨0,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩) (he _)
           map_add' := fun x y => (h _).eq ((h x).add (h y)) (by rw [he, map_add, map_add, he, he])
           map_mul' := fun x y => (h _).eq ((h x).mul (h y)) (by rw [he, map_mul, map_mul, he, he])
           commutes' := fun x => (h _).eq ((hasRoots_field p k x).map (algebraMap k A)) (he _) }

theorem projection_roots (x : A) : HasRoots p (projection p k A x) :=
  (exists_rooted p k A x).choose_spec.1

theorem projection_mod (x : A) : π (projection p k A x) = π x :=
  (exists_rooted p k A x).choose_spec.2

theorem projection_nil (x : A) : IsNilpotent (projection p k A x - x) :=
  Ideal.Quotient.eq.mp (projection_mod p k A x)

theorem projection_eq_zero {x : A} (hx : IsNilpotent x) : projection p k A x = 0 := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  apply (projection_roots p k A x).eq (show HasRoots p (0 : A) by simpa using projection_roots p k A 0)
  rw [projection_mod, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact hx

variable [Algebra k S]

theorem projection_comp_mod (f : A →ₐ[k] S) (x : A) :
    Ideal.Quotient.mk (nilradical S) (f (projection p k A x)) =
      Ideal.Quotient.mk (nilradical S) (f x) := by
  rw [Ideal.Quotient.eq, ← map_sub]
  exact (projection_nil p k A x).map f

theorem projection_comp_reduced [IsReduced S] (f : A →ₐ[k] S) (x : A) :
    f (projection p k A x) = f x := by
  rw [← sub_eq_zero, ← map_sub]
  exact isNilpotent_iff_eq_zero.mp ((projection_nil p k A x).map f)

end Algebra

section Bialgebra

variable [Bialgebra k A] [Module.Finite k A] [CharP A p]

local notation "P" => projection p k A
local notation "T" => A ⊗[k] A
local notation "π" => Ideal.Quotient.mk (nilradical T)
local notation "PP" => Algebra.TensorProduct.map P P

private theorem map_tensor_mod (t : T) : π (PP t) = π t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    let l : A →ₐ[k] T := Algebra.TensorProduct.includeLeft
    let r : A →ₐ[k] T := Algebra.TensorProduct.includeRight
    have he (x y : A) : x ⊗ₜ[k] y = l x * r y := by
      simp [l,r,Algebra.TensorProduct.tmul_mul_tmul]
    rw [Algebra.TensorProduct.map_tmul, he, he a b, map_mul, map_mul,
      projection_comp_mod p k A l, projection_comp_mod p k A r]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

private theorem map_tensor_roots [CharP (A ⊗[k] A) p] (t : T) : HasRoots p (PP t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    intro n
    obtain ⟨x,hx⟩ := projection_roots p k A a n
    obtain ⟨y,hy⟩ := projection_roots p k A b n
    exact ⟨x ⊗ₜ[k] y, by rw [Algebra.TensorProduct.tmul_pow, hx, hy, Algebra.TensorProduct.map_tmul]⟩
  | add s t hs ht => rw [map_add]; exact hs.add ht

/-- The stable Frobenius projection respects the bialgebra structure. -/
def bialgebraProjection : A →ₐc[k] A := by
  refine BialgHom.ofAlgHom P (AlgHom.ext (projection_comp_reduced p k A
    (Bialgebra.counitAlgHom k A))) (AlgHom.ext fun x => ?_)
  have : IsNoetherianRing T := IsNoetherianRing.of_finite k T
  have : Nontrivial T := (Bialgebra.counitAlgHom k T).toRingHom.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  let Δ := Bialgebra.comulAlgHom k A
  change PP (Δ x) = Δ (P x)
  exact (map_tensor_roots p k A (Δ x)).eq ((projection_roots p k A x).map Δ.toRingHom)
    ((map_tensor_mod p k A (Δ x)).trans (projection_comp_mod p k A Δ x).symm)

end Bialgebra

end Langlands.FiniteFrobenius
