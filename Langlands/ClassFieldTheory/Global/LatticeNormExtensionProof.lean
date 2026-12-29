import Langlands.ClassFieldTheory.Global.LatticeNormExtension
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Global.IdeleClassFundamentalTateInput
import Langlands.Cohomology.Tate.LatticeCupDetection
import Langlands.GaloisCohomology.Global.BrauerSequence.Hasse
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Extension of equivariant lattice maps modulo norms -/

noncomputable section

namespace Langlands.ClassFieldTheory.Global

open CategoryTheory NumberField Langlands.Global.AdelicFunctoriality
open Langlands.Tate Langlands.Endoscopy.LocalDuality
open scoped NumberField

universe u

namespace LatticeExtension

variable {G C X W : Type u} [Group G] [AddCommGroup C] [AddCommGroup X] [AddCommGroup W]
  (σ : Representation ℤ G C) (A : Representation ℤ G X) (B : Representation ℤ G W)

set_option backward.isDefEq.respectTransparency false

/-- For a split inclusion of abelian groups, use the kernel of the retraction
as the quotient lattice, transporting the action along the projection. -/
private theorem quotient_action (j : X →ₗ[ℤ] W) (r : W →ₗ[ℤ] X)
    (hr : ∀ x, r (j x) = x) (hj : ∀ g x, j (A g x) = B g (j x)) :
    ∃ (q : W →ₗ[ℤ] LinearMap.ker r) (ρ : Representation ℤ G (LinearMap.ker r)),
      (∀ w, (q w).val = w - j (r w)) ∧ (∀ x : LinearMap.ker r, q x.val = x) ∧
      (∀ g w, q (B g w) = ρ g (q w)) := by
  let q : W →ₗ[ℤ] LinearMap.ker r :=
    (LinearMap.id - j.comp r).codRestrict _ (by
      intro w
      change r (w - j (r w)) = 0
      rw [map_sub, hr, sub_self])
  have hq (x : LinearMap.ker r) : q x.val = x := by
    apply Subtype.ext
    change x.val - j (r x.val) = x.val
    rw [show r x.val = 0 from x.property, map_zero, sub_zero]
  have hqj (x : X) : q (j x) = 0 := by
    apply Subtype.ext
    change j x - j (r (j x)) = 0
    rw [hr, sub_self]
  let T (g : G) := q.comp ((B g).comp (LinearMap.ker r).subtype)
  have ht (g : G) (w : W) : q (B g w) = T g (q w) := by
    change q (B g w) = q (B g (w - j (r w)))
    rw [map_sub, map_sub, ← hj, hqj, sub_zero]
  refine ⟨q, { toFun := T, map_one' := ?_, map_mul' := ?_ }, fun _ => rfl, hq, ht⟩
  · apply LinearMap.ext
    intro x
    change q (B 1 x.val) = x
    rw [map_one, Module.End.one_apply, hq]
  · intro g h
    apply LinearMap.ext
    intro x
    change q (B (g * h) x.val) = T g (q (B h x.val))
    rw [map_mul, Module.End.mul_apply, ← ht]

private theorem split_extension [Module.Free ℤ W] [Module.Finite ℤ W]
    (hσ : DetectsLatticeCocycles σ)
    (j : X →ₗ[ℤ] W) (r : W →ₗ[ℤ] X)
    (hr : ∀ x, r (j x) = x) (hj : ∀ g x, j (A g x) = B g (j x))
    (p : X →+ C) (hp : ∀ g x, p (A g x) = σ g (p x))
    (h : ∀ (b : G → W) (d : G → G → X), b 1 = 0 →
      (∀ g k, j (d g k) = b g + B g (b k) - b (g * k)) →
      ∃ a : G → C, ∀ g k, p (d g k) = a g + σ g (a k) - a (g * k)) :
    ∃ f : W →+ C, (∀ g w, f (B g w) = σ g (f w)) ∧ ∀ x, p x = f (j x) := by
  obtain ⟨q, ρ, hq, hqs, hqρ⟩ := quotient_action A B j r hr hj
  let P := p.comp r.toAddMonoidHom
  let u (g : G) := (σ g).toAddMonoidHom.comp (P.comp (B g⁻¹).toAddMonoidHom)
  have hu (g : G) (w : W) : u g w = σ g (P (B g⁻¹ w)) := rfl
  have huj (g : G) (x : X) : u g (j x) = p x := by
    rw [hu, ← hj]
    change σ g (p (r (j (A g⁻¹ x)))) = p x
    rw [hr, hp, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hum (g k : G) (w : W) : u (g * k) w = σ g (u k (B g⁻¹ w)) := by
    rw [hu, hu, mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  let z (g : G) := (u g - P).comp (LinearMap.ker r).subtype.toAddMonoidHom
  have hzq (g : G) (w : W) : z g (q w) = u g w - P w := by
    change u g (q w).val - P (q w).val = _
    rw [hq, map_sub, map_sub, huj, show P (j (r w)) = p (r w) by
      change p (r (j (r w))) = _
      rw [hr]]
    abel
  have hz (g k : G) (x : LinearMap.ker r) :
      z (g * k) x = σ g (z k (ρ g⁻¹ x)) + z g x := by
    rw [← hqs x, ← hqρ, hzq, hzq, hzq, hum, map_sub, hu g]
    abel
  have hcup (b : G → LinearMap.ker r) (hb : ∀ g k, b (g * k) = b g + ρ g (b k)) :
      ∃ a : G → C, ∀ g k, σ g (z k (ρ g⁻¹ (b g))) = a g + σ g (a k) - a (g * k) := by
    let l (g : G) := (b g).val
    have hl (g : G) : q (l g) = b g := hqs _
    have hl1 : l 1 = 0 := by
      have he := hb 1 1
      rw [one_mul, map_one, Module.End.one_apply] at he
      have hb1 : b 1 = 0 := by exact add_left_cancel (he.symm.trans (add_zero _).symm)
      simp [l, hb1]
    let d (g k : G) := r (l g + B g (l k) - l (g * k))
    have hd (g k : G) : j (d g k) = l g + B g (l k) - l (g * k) := by
      have he : q (l g + B g (l k) - l (g * k)) = 0 := by
        rw [map_sub, map_add, hqρ, hl, hl, hl, hb, sub_self]
      exact (sub_eq_zero.mp ((hq _).symm.trans (congrArg Subtype.val he))).symm
    obtain ⟨a, ha⟩ := h l d hl1 hd
    refine ⟨fun g => a g - u g (l g), ?_⟩
    intro g k
    have he := ha g k
    rw [← huj (g * k), hd, map_sub, map_add, hum g k (B g (l k)),
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he
    rw [← hl, ← hqρ, hzq, map_sub, ← hum, ← hu, map_sub]
    dsimp only
    rw [show a g = u (g * k) (l g) + σ g (u k (l k)) - u (g * k) (l (g * k)) +
        a (g * k) - σ g (a k) by rw [he]; abel]
    abel
  obtain ⟨v, hv⟩ := hσ _ ρ z hz hcup
  refine ⟨P - v.comp q.toAddMonoidHom, ?_, ?_⟩
  · intro g w
    have he := hv g (q (B g w))
    rw [hzq, hu, ← hqρ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at he
    change P (B g w) - v (q (B g w)) = σ g (P w - v (q w))
    rw [map_sub, ← sub_add_cancel (σ g (P w)) (P (B g w)), he]
    abel
  · intro x
    have hqj : q (j x) = 0 := by
      apply Subtype.ext
      rw [hq, hr, sub_self]
      rfl
    change p x = p (r (j x)) - v (q (j x))
    rw [hr, hqj, map_zero, sub_zero]

private def translate (G X : Type u) [Group G] [AddCommGroup X] :
    Representation ℤ G (G → X) where
  toFun g := LinearMap.pi fun t => LinearMap.proj (g⁻¹ * t)
  map_one' := by
    apply LinearMap.ext
    intro f
    funext t
    change f ((1 : G)⁻¹ * t) = f t
    simp
  map_mul' g k := by
    apply LinearMap.ext
    intro f
    funext t
    change f ((g * k)⁻¹ * t) = f (k⁻¹ * (g⁻¹ * t))
    rw [mul_inv_rev, mul_assoc]

/-- Add a coinduced summand to split the inclusion over the integers.
Restriction of an equivariant map on that summand is a norm. -/
theorem extend [Fintype G] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ W] [Module.Finite ℤ W]
    (hσ : DetectsLatticeCocycles σ) (i : X →ₗ[ℤ] W)
    (hi : ∀ g x, i (A g x) = B g (i x))
    (p : X →+ C) (hp : ∀ g x, p (A g x) = σ g (p x))
    (h : ∀ (b : G → W) (d : G → G → X), b 1 = 0 →
      (∀ g k, i (d g k) = b g + B g (b k) - b (g * k)) →
      ∃ a : G → C, ∀ g k, p (d g k) = a g + σ g (a k) - a (g * k)) :
    ∃ (f : W →+ C) (v : X →+ C), (∀ g w, f (B g w) = σ g (f w)) ∧
      ∀ x, p x = f (i x) + ∑ g : G, σ g (v (A g⁻¹ x)) := by
  classical
  let T := Representation.prod B (translate G X)
  let j : X →ₗ[ℤ] W × (G → X) := i.prod (LinearMap.pi fun g => A g⁻¹)
  let r : W × (G → X) →ₗ[ℤ] X :=
    (LinearMap.proj (1 : G)).comp (LinearMap.snd ℤ W (G → X))
  have hr (x : X) : r (j x) = x := by
    change A (1 : G)⁻¹ x = x
    rw [inv_one, map_one, Module.End.one_apply]
  have hj (g : G) (x : X) : j (A g x) = T g (j x) := by
    apply Prod.ext (hi g x)
    funext t
    change A t⁻¹ (A g x) = A (g⁻¹ * t)⁻¹ x
    rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  have h' (b : G → W × (G → X)) (d : G → G → X) (hb : b 1 = 0)
      (hd : ∀ g k, j (d g k) = b g + T g (b k) - b (g * k)) :
      ∃ a : G → C, ∀ g k, p (d g k) = a g + σ g (a k) - a (g * k) :=
    h (fun g => (b g).1) d (congrArg Prod.fst hb) (fun g k => congrArg Prod.fst (hd g k))
  obtain ⟨u, hu, huj⟩ := split_extension σ A T hσ j r hr hj p hp h'
  let inW := LinearMap.inl ℤ W (G → X)
  let δ : X →ₗ[ℤ] W × (G → X) :=
    (LinearMap.inr ℤ W (G → X)).comp (LinearMap.single ℤ (fun _ : G => X) 1)
  refine ⟨u.comp inW.toAddMonoidHom, u.comp δ.toAddMonoidHom, ?_, ?_⟩
  · intro g w
    have he : inW (B g w) = T g (inW w) := by
      apply Prod.ext rfl
      funext t
      rfl
    exact (congrArg u he).trans (hu g (inW w))
  · intro x
    have he : j x = inW (i x) + ∑ g : G, T g (δ (A g⁻¹ x)) := by
      apply Prod.ext
      · rw [Prod.fst_add, Prod.fst_sum]
        change i x = i x + ∑ g : G, B g 0
        simp
      · rw [Prod.snd_add, Prod.snd_sum]
        funext t
        rw [Pi.add_apply, Finset.sum_apply]
        change A t⁻¹ x = 0 + ∑ g : G,
          Pi.single (M := fun _ : G => X) (1 : G) (A g⁻¹ x) (g⁻¹ * t)
        simp [Pi.single_apply, inv_mul_eq_one, eq_comm]
    rw [huj, he, map_add, map_sum]
    simp only [hu]
    rfl

end LatticeExtension

open GaloisCohomology

set_option backward.isDefEq.respectTransparency false

private theorem class_detects (F E : Type u) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E] :
    DetectsLatticeCocycles (integralAction (relativeIdeleClassRepresentation F E)) := by
  obtain ⟨c, hgen, hres, _⟩ := fundamentalClass_exists brauerInvariantFamily.{u}
    brauerInvariantFamily_spec
  apply IsTateClass.detectsLatticeCocycles (α := c F E)
  intro S
  obtain ⟨h1, h2, h3⟩ := fundamentalClass_subgroupConditions F E c hgen hres S
  have hmem : ∀ y, y ∈ AddSubgroup.zmultiples
      ((groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype
        (relativeIdeleClassRepresentation F E))) 2).hom (c F E)) := fun y =>
    h3 ▸ AddSubgroup.mem_top y
  refine ⟨ModuleCat.isZero_iff_subsingleton.mpr h1, ?_, fun y => ?_⟩
  · rw [← h2]
    exact addOrderOf_eq_card_of_forall_mem_zmultiples hmem
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmem y)
    exact ⟨m, hm.symm⟩

/-- The degree-two annihilator criterion gives an extension modulo a norm. -/
theorem latticeNormExtension : LatticeNormExtensionStatement.{u} := by
  intro F E _ _ _ _ _ _ X Y _ _ _ _ _ _ A B i _ hi p hp h
  let _ : AddCommGroup (Additive (IdeleClassGroup (𝓞 E) E)) := inferInstance
  let σ : Representation ℤ Gal(E/F) (Additive (IdeleClassGroup (𝓞 E) E)) :=
    integralAction (relativeIdeleClassRepresentation F E)
  let p' := MonoidHom.toAdditiveRight p
  have hp' (g : Gal(E/F)) (x : X) : p' (A g x) = σ g (p' x) :=
    congrArg Additive.ofMul (hp g x)
  have h' (b : Gal(E/F) → Y) (d : Gal(E/F) → Gal(E/F) → X) (hb : b 1 = 0)
      (hd : ∀ g k, i (d g k) = b g + B g (b k) - b (g * k)) :
      ∃ a : Gal(E/F) → Additive (IdeleClassGroup (𝓞 E) E),
        ∀ g k, p' (d g k) = a g + σ g (a k) - a (g * k) := by
    obtain ⟨a, ha⟩ := h b d hb hd
    exact ⟨fun g => Additive.ofMul (a g), fun g k => congrArg Additive.ofMul (ha g k)⟩
  have hσ : DetectsLatticeCocycles (C := Additive (IdeleClassGroup (𝓞 E) E)) σ :=
    class_detects F E
  obtain ⟨f, v, hf, hv⟩ := LatticeExtension.extend (C := Additive (IdeleClassGroup (𝓞 E) E))
    σ A B hσ i hi p' hp' h'
  refine ⟨AddMonoidHom.toMultiplicativeLeft f, AddMonoidHom.toMultiplicativeLeft v,
    fun g y => congrArg Additive.toMul (hf g y), ?_⟩
  intro x
  exact congrArg Additive.toMul (hv x)

end Langlands.ClassFieldTheory.Global
