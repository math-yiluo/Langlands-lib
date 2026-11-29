import Langlands.GroupScheme.Rational.NumberFieldTrialitarianQuadraticQuasiSplit
import Langlands.GroupScheme.Rational.CubicCentralObstructionQuadratic
import Langlands.GroupScheme.Rational.InnerFormTrivialityBaseChange
import Langlands.GroupScheme.Rational.StarFieldQuadraticRestriction
import Langlands.GroupScheme.Rational.TotallyComplexQuasiSplitTrialitarian
import Langlands.GroupScheme.Rational.TrialitarianQuasiSplitModel
import Langlands.GroupScheme.Rational.TypeD4StarScalarExtension
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormExistenceProof
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.CentralIsogeny.FiniteGaloisCoefficientLift
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingGaloisReduction

/-! # Quadratic quasi-splitting from vanishing for quasi-split trialitarian groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.ClassFieldTheory.Global

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private theorem isCentralIsogeny_of_isAdjointQuotient_of_semisimple {F : Type u} [Field F]
    {G A : GroupScheme (Spec (CommRingCat.of F))} {f : G ⟶ A}
    (h : IsAdjointQuotient f) (hG : IsSemisimple G) : IsCentralIsogeny f := by
  obtain ⟨Z, z, hz, hzfin⟩ := hG.hasFiniteCenter
  let e := h.centerKernelIso hz
  let : IsIso e.inv.hom.hom := (Grp.forget (Over (Spec (CommRingCat.of F)))).map_isIso e.inv
  let : IsIso e.inv.hom.hom.left := (Over.forget (Spec (CommRingCat.of F))).map_isIso e.inv.hom.hom
  let : IsFinite Z.X.hom := hzfin
  let : IsFinite (kernel f).X.hom := by
    rw [← Over.w e.inv.hom.hom]
    infer_instance
  let : Flat f.hom.hom.left := h.flat
  let : Surjective f.hom.hom.left := h.surjective
  let : IsAffineHom G.X.hom := h.isConnectedReductive.isAffineHom
  let : IsAffineHom A.X.hom := h.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  let : IsAffineHom f.hom.hom.left := isAffineHom_of_isAffine _
  exact ⟨⟨isFinite_of_finite_kernel f, h.flat, h.surjective⟩, h.locallyOfFinitePresentation,
    h.kernelCenter.isCentral⟩

private theorem isTrivial_baseChangePullback_of_fieldRefine {F K L E : Type u}
    [Field F] [Field K] [Field L] [Field E] [Algebra F K] [Algebra F L] [Algebra F E]
    [Algebra L E] [IsScalarTower F L E] [FiniteDimensional F E]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {ξ : Cocycle G (GaloisCocycle.cover F L)}
    (h : ((ξ.refine (GaloisCocycle.coverMap F L E)).baseChangePullback
      (algebraBaseMap F K)).IsTrivial) :
    (ξ.baseChangePullback (algebraBaseMap F K)).IsTrivial := by
  let b := algebraBaseMap F K
  let r := GaloisCocycle.coverMap F L E
  let U := GaloisCocycle.cover F E
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F E
  let : Surjective U.hom := hs
  let : Flat U.hom := hf
  let : QuasiCompact U.hom := hq
  let : Surjective ((Over.pullback b).obj U).hom :=
    inferInstanceAs (Surjective (Limits.pullback.snd U.hom b))
  let : Flat ((Over.pullback b).obj U).hom := inferInstanceAs (Flat (Limits.pullback.snd U.hom b))
  let : QuasiCompact ((Over.pullback b).obj U).hom :=
    inferInstanceAs (QuasiCompact (Limits.pullback.snd U.hom b))
  apply Cocycle.IsTrivial.of_refine_fpqcCover ((Over.pullback b).map r)
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun x y => ?_⟩
  exact (Cocycle.baseChange_pullback_refine_toFun ξ r b x y).symm.trans (ha x y)

/-- Over a totally imaginary quadratic extension disjoint from its star field,
a simply connected trialitarian group becomes quasi-split, given cocycle
vanishing for its quasi-split form over such extensions. -/
theorem numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing
    (hvan : TotallyComplexQuasiSplitTrialitarianCocycleVanishingStatement.{u}) :
    NumberFieldTrialitarianQuadraticQuasiSplitStatement.{u} := by
  intro F _ _ G _ _ d e hsc habs hD hno
  obtain ⟨q⟩ := quasiSplitInnerFormExistence F G hsc.isSemisimple.isConnectedReductive
  have hM := q.isSimplyConnected_model hsc
  have hMa := q.isAbsolutelyAlmostSimple_model habs
  let : IsAffineHom q.model.X.hom := q.isQuasiSplit.isConnectedReductive.isAffineHom
  let : Smooth q.model.X.hom := q.isQuasiSplit.isConnectedReductive.smooth
  obtain ⟨d₀, e₀, hD₀, hno₀⟩ := q.exists_trialitarianIndex_model hsc d e hD hno
  have hf := isCentralIsogeny_of_isAdjointQuotient_of_semisimple q.isAdjointQuotient hM.isSemisimple
  let a := e.symm 0
  have ha : e a ≠ 1 := by simp [a]
  let B := d.starVertexField a
  have hnoFixed : ¬ ∃ v, e v ≠ 1 ∧ ∀ σ, d.star σ v = v := by
    rintro ⟨v, hv, hfix⟩
    obtain ⟨σ, hσ⟩ := hno v hv
    exact hσ (hfix σ)
  have hB : Module.finrank F B = 3 :=
    d.finrank_starVertexField_of_D4_no_fixed_leaf e hD hnoFixed a ha
  let : FiniteDimensional F B := Module.finite_of_finrank_pos (by rw [hB]; decide)
  let : FiniteDimensional F d.starField := d.finiteDimensional_starField
  obtain ⟨i⟩ := q.nonempty_kernelIsoCenter
    (CommGroupScheme.groupHom d.toralCenter.torusMap ≫ d.pinning.inclusion)
    d.toralCenter.isCenter
  obtain ⟨j⟩ := d.nonempty_centerIsoNormOneTorsion_of_D4_no_fixed_leaf e hD hsc hno a ha
  let L := q.carrier
  let : NumberField L := NumberField.of_module_finite F L
  obtain ⟨D, hDfin, hDgal, ⟨k⟩⟩ := exists_finite_galois_algHom F B
  let : NumberField D := NumberField.of_module_finite F D
  obtain ⟨M, _, _, _, _, _, _, _, _⟩ := FundamentalClass.exists_galois_tower F L D
  let : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  let kB : B →ₐ[F] M := (IsScalarTower.toAlgHom F D M).comp k
  let : Algebra B M := kB.toRingHom.toAlgebra
  let : IsScalarTower F B M := IsScalarTower.of_algHom kB
  let r := GaloisCocycle.coverMap F L M
  obtain ⟨E, _, _, _, _, _, _, ⟨lift⟩⟩ := hf.exists_finiteGalois_refine_galoisLift (q.cocycle.refine r)
  let : Algebra B E := Algebra.compHom E (algebraMap B M)
  let : IsScalarTower B M E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F B E := IsScalarTower.to₁₂₄ F B M E
  obtain ⟨Q, hQfin, hQgal, hQdeg, hQcomplex, hdisj, N, _, _, _, _, _, _, _, _, α, hα⟩ :=
    hf.exists_quadratic_lift_of_cubicNormOneTwoTorsion (D₀ := d.starField) lift hB (i ≪≫ j)
  refine ⟨Q, hQfin, hQgal, hQdeg, hQcomplex, hdisj, ?_⟩
  let : NumberField Q := NumberField.of_module_finite F Q
  let b := algebraBaseMap F Q
  let GQ := (GroupScheme.baseChange b).obj q.model
  have hqs : IsQuasiSplit GQ := q.isQuasiSplit.fieldExtension
  let : IsAffineHom GQ.X.hom := hqs.isConnectedReductive.isAffineHom
  let : Smooth GQ.X.hom := hqs.isConnectedReductive.smooth
  obtain ⟨dQ, eQ, hDQ, hnoQ⟩ := d₀.exists_D4_index_of_not_three_dvd_finrank Q e₀ hD₀ hno₀
    (by simp [hQdeg])
  have htriv : α.IsTrivial := hvan Q GQ dQ eQ (isSimplyConnectedFieldExtension F Q q.model hM)
    (hMa.baseChange_of_algebraicExtension (K := Q)) hqs hDQ hnoQ N α
  have hm := htriv.map ((GroupScheme.baseChange b).map q.quotient)
  rw [hα] at hm
  have hp := GaloisCocycle.isTrivial_baseChange_of_scalarExtension _ hm
  exact q.isQuasiSplit_baseChange_of_isTrivial
    (isTrivial_baseChangePullback_of_fieldRefine (isTrivial_baseChangePullback_of_fieldRefine hp))

end Langlands.GroupScheme
