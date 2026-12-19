import Langlands.Endoscopy.Weighted.DualNeutralAnnihilator
import Langlands.Endoscopy.Nonstandard.AnnihilatorSaturation
import Langlands.Endoscopy.LocalDuality.ComponentsProof

/-! # Identity components from saturated character equations -/

namespace Langlands.Endoscopy.Weighted

open Multiplicative Nonstandard
open private exists_additive_log from Langlands.Endoscopy.LocalDuality.ComponentsProof

variable (D : BasedDatum) (A : AddSubgroup D.Y)

/-- A character annihilating the saturation has an additive logarithm vanishing on `A`. -/
private theorem log_vanishing (χ : DualTorus D) (hχ : χ ∈ latticeAnnihilator (latticeSaturation A)) :
    ∃ l : D.Y →ₗ[ℤ] ℂ, (∀ x ∈ A, l x = 0) ∧ ∀ x, Complex.exp (l x) = (χ (ofAdd x) : ℂ) := by
  let q := QuotientAddGroup.mk' A
  have : Module.Finite ℤ (D.Y ⧸ A) :=
    Module.Finite.of_surjective q.toIntLinearMap QuotientAddGroup.mk_surjective
  let ψ := (QuotientAddGroup.lift A χ.toAdditiveRight
    (fun x hx => hχ (ofAdd x) (le_latticeSaturation A hx))).toMultiplicativeLeft
  have hψ (t : Submodule.torsion ℤ (D.Y ⧸ A)) : ψ (ofAdd t.val) = 1 := by
    have : Finite (Submodule.torsion ℤ (D.Y ⧸ A)) :=
      Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective t.val
    rw [← hx]
    apply hχ (ofAdd x)
    refine ⟨addOrderOf t, addOrderOf_pos t, (QuotientAddGroup.eq_zero_iff _).mp ?_⟩
    rw [toAdd_ofAdd, QuotientAddGroup.mk_nsmul, hx]
    exact congrArg Subtype.val (addOrderOf_nsmul_eq_zero t)
  obtain ⟨L, hL⟩ := exists_additive_log ψ hψ
  refine ⟨L.comp q.toIntLinearMap, fun x hx => ?_, fun x => hL (q x)⟩
  change L (QuotientAddGroup.mk x) = 0
  rw [(QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]

/-- In the evaluation topology the identity component is obtained by saturating the lattice. -/
theorem dualNeutral_latticeAnnihilator :
    dualNeutral D (latticeAnnihilator A) = latticeAnnihilator (latticeSaturation A) := by
  let S := latticeAnnihilator A
  let ev : S →* (D.Y → ℂˣ) :=
    { toFun := fun t y => t.val (ofAdd y)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let : TopologicalSpace S := TopologicalSpace.induced ev inferInstance
  let : IsTopologicalGroup S := isTopologicalGroup_induced ev
  change (Subgroup.connectedComponentOfOne S).map S.subtype = _
  apply le_antisymm
  · rintro _ ⟨χ, hχ, rfl⟩ y ⟨n, hn, hy⟩
    have : NeZero n := ⟨hn.ne'⟩
    let f := fun t : S => ev t y.toAdd
    have hf : Continuous f := (continuous_apply y.toAdd).comp
      (show Continuous ev from continuous_induced_dom)
    have hfin : (f '' connectedComponent 1).Finite := by
      refine (Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity n ℂ))).subset ?_
      rintro _ ⟨t, _, rfl⟩
      apply (mem_rootsOfUnity n _).mpr
      change t.val (ofAdd y.toAdd) ^ n = 1
      rw [← map_pow, ← ofAdd_nsmul]
      exact t.property _ hy
    have hc : IsPreconnected (f '' connectedComponent 1) :=
      isPreconnected_connectedComponent.image f hf.continuousOn
    exact (hc.isDiscrete_iff_subsingleton.mp hfin.isDiscrete)
      ⟨χ, hχ, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩
  · intro χ hχ
    obtain ⟨l, hl, he⟩ := log_vanishing D A χ hχ
    let F : ℂ → S := fun z =>
      ⟨Complex.expMonoidHom.toHomUnits.comp (z • l).toAddMonoidHom.toMultiplicative, by
        intro y hy
        apply Units.ext
        change Complex.exp (z * l y.toAdd) = 1
        rw [hl y.toAdd hy, mul_zero, Complex.exp_zero]⟩
    have hf : Continuous F := by
      apply (continuous_induced_rng (f := ev)).mpr
      refine continuous_pi fun y => Units.isEmbedding_val₀.continuous_iff.mpr ?_
      change Continuous (fun z : ℂ => Complex.exp (z * l y))
      exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
    have h0 : F 0 = 1 := by
      refine Subtype.ext (MonoidHom.ext fun y => Units.ext ?_)
      change Complex.exp (0 * l y.toAdd) = 1
      rw [zero_mul, Complex.exp_zero]
    have : PreconnectedSpace ℂ := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
    refine ⟨F 1, (isPreconnected_range hf).subset_connectedComponent ⟨0, h0⟩ ⟨1, rfl⟩, ?_⟩
    refine MonoidHom.ext fun y => Units.ext ?_
    change Complex.exp (1 * l y.toAdd) = (χ y : ℂ)
    rw [one_mul, he, ofAdd_toAdd]

/-- The identity component is the annihilator of the saturation and has finite index. -/
theorem dualNeutralAnnihilator : DualNeutralAnnihilatorStatement D := by
  intro A
  refine ⟨dualNeutral_latticeAnnihilator D A, ?_⟩
  rw [dualNeutral_latticeAnnihilator]
  exact (annihilatorQuotient D.Y A (latticeSaturation A) (le_latticeSaturation A)
    (isFiniteRelIndex_latticeSaturation A)).2.1

end Langlands.Endoscopy.Weighted
