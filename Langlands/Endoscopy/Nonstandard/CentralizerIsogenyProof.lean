import Langlands.Endoscopy.Nonstandard.UnitRealizationMasses
import Langlands.Endoscopy.Nonstandard.RealizationBoundsProof
import Langlands.Endoscopy.Nonstandard.UnramifiedActionProof
import Langlands.Endoscopy.Weighted.SplittingFieldPinnedChart
import Langlands.Endoscopy.Nonstandard.TripleAssemblyProof
import Langlands.Endoscopy.Weighted.SplittingFieldIsogeny
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof
import Langlands.Ngo.Nonstandard.TorusRealizationProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.Ngo.Nonstandard.TorusHaarProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Isogenies of the stabilizers of matched regular points -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open Weighted.SplittingFieldLift GeometricLie MulAction
open scoped _root_.CategoryTheory.MonObj Weighted.RationalLie GroupScheme.Lie.FieldLie

attribute [local instance] pointTopology Nonstandard.lieTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Helpers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Two rational points that are exponentials of the same Lie vector agree. -/
theorem isLieExponential_unique {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {X : Additive (lieKernel G F)} {s t : rationalPoints G}
    (hs : IsLieExponential G X s) (ht : IsLieExponential G X t) : s = t := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{0} F G inferInstance inferInstance
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply ρ.rationalMatrix_injective
  apply Units.ext
  exact (hs n ρ).unique (ht n ρ)

open private Langlands.Endoscopy.Weighted.RationalLie.TorusChart.equiv_range
  Langlands.Endoscopy.Weighted.RationalLie.TorusChart.range_commutant
  from Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof

/-- **The torus of a regular rational vector, on rational points.** A maximal
torus representing the centralizer of `Y` identifies its rational points with
the stabilizer and its Lie algebra with the centralizer of `Y`, and carries a
local exponential. -/
theorem side_chart [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (Y : Additive (lieKernel H F))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    (j : T.toGrp ⟶ H) (hm : IsMaximalTorus j)
    (hr : (Lie.elementCentralizer H Y.toMul).IsRepresentedBy j) :
    ∃ (b : rationalPoints T.toGrp ≃ₜ* stabilizer (rationalPoints H) Y)
      (a : LinearMap.ker (LieModule.toEnd F (Additive (lieKernel H F))
        (Additive (lieKernel H F)) Y) ≃ₜ+ Additive (lieKernel T.toGrp F))
      (d : RationalLie.SubgroupExp (Additive (lieKernel T.toGrp F)) (rationalPoints T.toGrp)),
      (∀ z, (b z).val = rationalPoints.map j z) ∧
      (∀ y, Lie.targetMapLinear j F (a y) = y.val) ∧
      ∀ x ∈ d.src, IsLieExponential T.toGrp x (d.f x) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : Smooth T.toGrp.X.hom := hm.1.smooth
  have : Mono j.hom.hom := hr.1
  obtain ⟨b, hb⟩ := (RationalLie.stabilizerStatement H Y).2 j hm.2.1 hr
  have : IsModuleTopology F (Additive (lieKernel H F)) := ⟨rfl⟩
  have : IsModuleTopology F (Additive (lieKernel T.toGrp F)) := ⟨rfl⟩
  have : ContinuousAdd (Additive (lieKernel H F)) := ModuleTopology.continuousAdd F _
  have : ContinuousAdd (Additive (lieKernel T.toGrp F)) := ModuleTopology.continuousAdd F _
  obtain ⟨a, ha⟩ := Langlands.Endoscopy.Weighted.RationalLie.TorusChart.equiv_range (Lie.targetMapLinear j F) (Lie.targetMapLinear_injective j F)
    _ (Langlands.Endoscopy.Weighted.RationalLie.TorusChart.range_commutant Y j hr)
  obtain ⟨d, hd⟩ := RationalLie.TorusChart.exists_chart hm.1
  exact ⟨b, a, d, hb, ha, hd⟩

end Helpers

section Pinned

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

theorem pin_isTorus (P : GaloisPinningData F K G) : IsTorus P.torus.toGrp :=
  ⟨K, inferInstance, inferInstance, P.isSplitTorus⟩

theorem toralRegular_sepValues (φ : SeparableClosure F ≃ₐ[F] K) (P : GaloisPinningData F K G)
    {U : ToralPoint (pinningDatum P) K} (hU : ToralRegular U) :
    ToralRegular (sepValues φ P U) :=
  fun i => (map_ne_zero φ.symm).mpr (hU i)

end Pinned

open private Langlands.Ngo.Nonstandard.points_comp_power
  from Langlands.Ngo.Nonstandard.TorusHaarProof

/-- **Isogenies of matched stabilizers.** The bound `N = 0` works: for every
residue characteristic the stabilizers of matched regular points are related
by an isogeny of their maximal tori and its partner, with composites the power
`m ^ 2`, and the differential of the first is `m` times the centralizer
identification. -/
theorem centralizerIsogeny : CentralizerIsogenyStatement := by
  intro n
  refine ⟨0, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T _ _ _ hb X hX Y Z hY hZ e he
  obtain ⟨g, h, hgY, hhZ, hV⟩ := he
  have hprime : (ringChar (LocalField.ResidueField F)).Prime :=
    CharP.prime_ringChar (LocalField.ResidueField F)
  have : Fact (ringChar (LocalField.ResidueField F)).Prime := ⟨hprime⟩
  let φ : SeparableClosure F ≃ₐ[F] K := IsAlgClosure.equiv F (SeparableClosure F) K
  have : CharZero (SeparableClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (SeparableClosure F)).injective
  have : IsAffineHom A.pin.torus.toGrp.X.hom :=
    (pin_isTorus A.pin).isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom B.pin.torus.toGrp.X.hom :=
    (pin_isTorus B.pin).isConnectedReductive_of_fieldSplitting.isAffineHom
  have hXB : ToralRegular (T.toLeviTriple.lieMap X) :=
    (T.toLeviTriple.toralRegular_lieMap_iff X).mp hX
  obtain ⟨T₁, j₁, c₁, hm₁, hr₁, hc₁⟩ := sep_torus φ A.pin hX hgY
  obtain ⟨T₂, j₂, c₂, hm₂, hr₂, hc₂⟩ := sep_torus φ B.pin hXB hhZ
  have : IsAffineHom T₁.toGrp.X.hom := hm₁.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom T₂.toGrp.X.hom := hm₂.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let ρ := jointCommonAction T.toLeviTriple φ
  let M : LeviPair ρ := fullLeviPair T.toLeviTriple ρ
  let π := (jointAction A B φ).rangeRestrict
  let e₁ := (sepDatum φ A.pin).weightEquiv.trans (chartPullback c₁)
  let e₂ := (sepDatum φ B.pin).weightEquiv.trans (chartPullback c₂)
  have hch₁ : ToralChart Set.univ ρ.first π (sepValues φ A.pin X) e₁ :=
    sep_chart φ A.pin ρ.first π (pinnedChart_sep φ A.pin ρ.first π (transportedAction_apply A φ))
      hgY hr₁ hc₁
  have hch₂ : ToralChart Set.univ ρ.second π (sepValues φ B.pin (T.toLeviTriple.lieMap X)) e₂ :=
    sep_chart φ B.pin ρ.second π (pinnedChart_sep φ B.pin ρ.second π (transportedAction_apply B φ))
      hhZ hr₂ hc₂
  let hΩ : ToralUnits T.j (SeparableClosure F) := DiagramCartanProof.toralUnits T.j _
  let hK : ToralUnits T.j K := DiagramCartanProof.toralUnits T.j K
  have htr : toralTransport T.j _ hΩ (sepValues φ A.pin X) =
      sepValues φ B.pin (T.toLeviTriple.lieMap X) :=
    toralTransport_postcomp hK hΩ (sepInt φ) X
  have : Finite A.datum.datum.weylGroup := Langlands.Ngo.finite_weylGroup _
  have hW : IsUnit (Nat.card A.datum.datum.weylGroup : SeparableClosure F) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hcompat : CompatibleTori T.j e₁ e₂ :=
    toralCentralizers ρ M π hΩ (sepValues φ A.pin X) e₁ e₂ hW
      (toralRegular_sepValues φ A.pin hX) hch₁ (by rw [htr]; exact hch₂)
  have hgood : GoodPrime T.j (ringChar (LocalField.ResidueField F)) :=
    (padicComparison T.j _).mpr (latticeCompatible_of_coroots T.j T.τ T.b
      (A.pin.corootSpan_eq_top_of_simplyConnected T.sc₁)
      (B.pin.corootSpan_eq_top_of_simplyConnected T.sc₂) T.coroots _ hb)
  obtain ⟨m, f, f', hcop, hf, -, hff, hff'⟩ :=
    torusRealization T.j _ e₁ e₂ hm₁.1 hm₂.1 hgood hcompat
  obtain ⟨b₁, a₁, d₁, hb₁, ha₁, hd₁⟩ := side_chart Y j₁ hm₁ hr₁
  obtain ⟨b₂, -, -, hb₂, -, -⟩ := side_chart Z j₂ hm₂ hr₂
  have hcf : Continuous (rationalPoints.map (CommGroupScheme.groupHom f)) :=
    continuous_rationalPointMap F (CommGroupScheme.groupHom f).hom.hom
  have hcf' : Continuous (rationalPoints.map (CommGroupScheme.groupHom f')) :=
    continuous_rationalPointMap F (CommGroupScheme.groupHom f').hom.hom
  let F₁ := b₂.toMonoidHom.comp
    ((rationalPoints.map (CommGroupScheme.groupHom f)).comp b₁.symm.toMonoidHom)
  let F₂ := b₁.toMonoidHom.comp
    ((rationalPoints.map (CommGroupScheme.groupHom f')).comp b₂.symm.toMonoidHom)
  refine ⟨m ^ 2, m, F₁, F₂, (Nat.Prime.coprime_iff_not_dvd hprime).mp (hcop.pow_right 2),
    (Nat.Prime.coprime_iff_not_dvd hprime).mp hcop,
    b₂.continuous.comp (hcf.comp b₁.symm.continuous),
    b₁.continuous.comp (hcf'.comp b₂.symm.continuous), fun t => ?_, fun s => ?_, ?_⟩
  · change b₁ (rationalPoints.map _ (b₂.symm (b₂ (rationalPoints.map _ (b₁.symm t))))) = _
    rw [ContinuousMulEquiv.symm_apply_apply, Langlands.Ngo.Nonstandard.points_comp_power hff, map_pow,
      ContinuousMulEquiv.apply_symm_apply]
  · change b₂ (rationalPoints.map _ (b₁.symm (b₁ (rationalPoints.map _ (b₂.symm s))))) = _
    rw [ContinuousMulEquiv.symm_apply_apply, Langlands.Ngo.Nonstandard.points_comp_power hff', map_pow,
      ContinuousMulEquiv.apply_symm_apply]
  refine ⟨a₁ ⁻¹' d₁.src, d₁.op.preimage a₁.continuous, ?_, ?_⟩
  · change a₁.toAddEquiv 0 ∈ d₁.src
    rw [AddEquiv.map_zero]
    exact d₁.src.zero_mem
  intro V hVO t ht
  obtain ⟨U, hU₁, hU₂⟩ := hV V
  have hv : Lie.targetMapLinear j₁ F (a₁ V) = V.val := ha₁ V
  have hexp₁ : IsLieExponential T₁.toGrp (a₁ V) (d₁.f (a₁ V)) := hd₁ (a₁ V) hVO
  have hexpA : IsLieExponential A.group V.val (rationalPoints.map j₁ (d₁.f (a₁ V))) := by
    rw [← hv]
    exact hexp₁.map j₁
  have htv : b₁ (d₁.f (a₁ V)) = t :=
    Subtype.ext ((hb₁ _).trans (isLieExponential_unique hexpA ht))
  have hlie : Lie.targetMapLinear j₂ F
      (Lie.targetMapLinear (CommGroupScheme.groupHom f) F (a₁ V)) = m • (e V).val :=
    target_target_multiple φ A.pin B.pin hK hΩ hr₁.1 hc₁ hc₂ hf hU₁ hU₂ (a₁ V) hv
  change IsLieExponential B.group (m • (e V).val)
    (b₂ (rationalPoints.map (CommGroupScheme.groupHom f) (b₁.symm t))).val
  rw [hb₂, ← htv, ContinuousMulEquiv.symm_apply_apply, ← hlie]
  exact (hexp₁.map (CommGroupScheme.groupHom f)).map j₂

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
