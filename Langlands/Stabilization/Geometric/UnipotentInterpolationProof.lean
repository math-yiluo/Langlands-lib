import Langlands.Stabilization.Geometric.UnipotentInterpolation
import Langlands.Stabilization.Geometric.UnipotentClassProof
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Prescribing the measured values at rational unipotent classes -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u t s

namespace Langlands.Stabilization.Geometric

open Descent

private theorem eval_surjective {I : Type*} {V : Type*} [Finite I] [AddCommGroup V] [Module ℂ V]
    (L : I → V →ₗ[ℂ] ℂ) (hL : LinearIndependent ℂ L) :
    Function.Surjective (LinearMap.pi L) := by
  let := Fintype.ofFinite I
  apply LinearMap.dualMap_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro φ hφ
  let e := Pi.basisFun ℂ I
  have hh (y : I → ℂ) : ∑ i, φ (e i) * y i = φ y := by
    conv => rhs; rw [← e.sum_repr y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, Pi.basisFun_repr]
  have hsum : ∑ i, φ (e i) • L i = 0 := by
    ext x
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact (hh (LinearMap.pi L x)).trans (DFunLike.congr_fun hφ x)
  exact e.ext fun i => (Fintype.linearIndependent_iff.mp hL (fun j => φ (e j)) hsum i)

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

/-- The invariant distributions at all unipotent labels belong to one basis. -/
theorem DistributionBasis.independent_invariantUnip (D : DistributionBasis ζ S T) :
    LinearIndependent ℂ D.invariantUnip := by
  cases isEmpty_or_nonempty ↥D.Γunip with
  | inl _ => exact linearIndependent_empty_type
  | inr h =>
    obtain ⟨a⟩ := h
    let p := a.val.1
    have ex (b : ↥D.Γunip) : ∃ j : D.gamma p, b.val = ⟨p, j⟩ := by
      have hb : b.val.1 = p := ((D.mem_Γunip_iff_part _).mp b.property).unique
        ((D.mem_Γunip_iff_part _).mp a.property)
      generalize b.val = y at hb ⊢
      obtain ⟨p', j⟩ := y
      change p' = p at hb
      subst p'
      exact ⟨j, rfl⟩
    choose j hj using ex
    have hi : Function.Injective j := by
      intro b c e
      apply Subtype.ext
      rw [hj b, hj c, e]
    have he : ⇑D.invariantUnip = (D.U p).subtype ∘ D.A p ∘ j := by
      funext b
      change D.invariant b.val = _
      rw [hj b]
      rfl
    rw [he]
    exact ((D.A p).linearIndependent.comp j hi).map' _ (Submodule.ker_subtype _)

/-- Prescribe compatible values after identifying repeated labels, and use
single-coordinate tests to recover independence before projection. -/
theorem unipotentInterpolation : UnipotentInterpolationStatement.{u,t,s} := by
  intro F _ _ G Z ζ S T D K hK B _ P
  let l : B → ↥D.Γunip := fun b => ⟨D.orbital (P.rep b).orbitalClass, P.unip b⟩
  have he (b b' : B) : l b = l b' ↔
      (P.rep b).unipotentFactorClass = (P.rep b').unipotentFactorClass :=
    Subtype.ext_iff.trans ((unipotentClass D K hK _ (P.unip b)).2.2.2.2.2.2.1 _ (P.unip b'))
  have hv (b : B) (f : T.space) (c : ℂ) : OrbitalLift.value (P.measure b) f = c ↔
      D.invariantUnip (l b) f = c / (P.ratio b : ℂ) := by
    rw [(P.realizes b).value_eq, eq_div_iff (P.ratio b).ne_zero, mul_comm]
    rfl
  have interp (c : B → ℂ) : (∃ f : T.space, ∀ b, OrbitalLift.value (P.measure b) f = c b) ↔
      ∀ b b', (P.rep b).unipotentFactorClass = (P.rep b').unipotentFactorClass →
        c b / (P.ratio b : ℂ) = c b' / (P.ratio b' : ℂ) := by
    constructor
    · rintro ⟨f, hf⟩ b b' hb
      rw [← (hv b f _).mp (hf b), ← (hv b' f _).mp (hf b'), (he b b').mpr hb]
    intro hc
    let L := D.invariantUnip ∘ (Subtype.val : ↥(Set.range l) → ↥D.Γunip)
    have hL : LinearIndependent ℂ L := D.independent_invariantUnip.comp _ Subtype.val_injective
    choose j hj using fun i : ↥(Set.range l) => i.property
    obtain ⟨f, hf⟩ := eval_surjective L hL (fun i => c (j i) / (P.ratio (j i) : ℂ))
    refine ⟨f, fun b => (hv b f _).mpr ?_⟩
    let i : ↥(Set.range l) := ⟨l b, b, rfl⟩
    exact (congrFun hf i).trans (hc (j i) b ((he _ _).mp (hj i)))
  refine ⟨interp, ?_⟩
  intro hinj X J hJ
  let := Fintype.ofFinite B
  apply Fintype.linearIndependent_iff.mpr
  intro a ha b
  obtain ⟨f, hf⟩ := (interp (fun i => if i = b then 1 else 0)).mpr
    (fun i j h => by rw [hinj h])
  obtain ⟨d, hd⟩ := hJ f
  have h := congrFun ha d
  simpa [Finset.sum_apply, hd, hf] using h

end Langlands.Stabilization.Geometric
