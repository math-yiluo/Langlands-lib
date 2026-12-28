import Langlands.Endoscopy.LieTrace.RegularReductionConverse
import Langlands.Endoscopy.Nonstandard.RealizationBoundsProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.ConnectedFamiliesProof
import Langlands.GroupScheme.Derived.CenterReduction
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.SubgroupCellDimension
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.Ngo.LieRegularTangent
import Langlands.Ngo.Local.PinnedCentrePoints
import Langlands.Ngo.RegularCentralizerPathsProof

/-! # The full centralizer of a toral vector in large characteristic -/

noncomputable section
universe u

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open Weighted Weighted.RationalLie LieKernel
open scoped ValuativeRel GroupScheme.Lie.FieldLie CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

private theorem connected_of_surj_components {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ConnectedSpace X] {f : X → Y} (h : Continuous f)
    (hs : Function.Surjective h.connectedComponentsMap) : ConnectedSpace Y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨f x, Set.eq_univ_of_forall fun y => ?_⟩
  obtain ⟨z, hz⟩ := hs (ConnectedComponents.mk y)
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe z
  have he : ConnectedComponents.mk w = ConnectedComponents.mk x := by
    rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  exact ConnectedComponents.coe_eq_coe'.mp (hz.symm.trans (congrArg h.connectedComponentsMap he))

section Geometric

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]

/-- A maximal torus in a Lie centralizer of the same dimension meets every
component in good characteristic. For a toral element this gives an isomorphism. -/
theorem isIso_torusFactor_of_dimension (hG : IsConnectedReductive G) {i : T.toGrp ⟶ G}
    (hi : IsMaximalTorus i) (v : lieKernel T.toGrp k) {j : C ⟶ G}
    (hj : IsClosedSubgroup j) (hrep : (elementCentralizer G (targetMap i k v)).IsRepresentedBy j)
    (f : T.toGrp ⟶ C) (hf : f ≫ j = i)
    (hd : Lie.dimension C = Lie.dimension T.toGrp) {n : ℕ}
    (hn : Lie.dimension T.toGrp ≤ n) (hp : eventualBound n < ringChar k) : IsIso f := by
  have := hG.smooth
  have := hi.1.smooth
  have := hi.1.connectedSpace
  have hs := toriAreSplit_of_isSepClosed k _ hi.1
  have hsemi := (isSemisimpleElement_of_isSplitTorus hs v).map i
  have : Smooth C.X.hom := smooth_elementCentralizer_of_isSemisimple G hsemi j hrep hj
  obtain ⟨p⟩ := splitPinningExistence k G hG T hs i hi
  have := p.isSplitTorus.isAffineHom
  have hrank : Module.finrank ℤ (characterLattice p.torus) = Lie.dimension T.toGrp :=
    (IsSplitTorus.finrank_characterLattice_eq_lieDimension p.isSplitTorus).trans
      (p.isMaximalTorus.lieDimension_eq hi hG)
  have hgood : Ngo.GoodCharacteristic k p.base := by
    refine Or.inr ?_
    have hc : Ngo.coxeterBound p.base ≤ n * (n * minorBound n * 4) + 1 :=
      Nonstandard.PrescribedDiagrams.Realization.coxeterBound_le_rank
        (Ngo.Local.datumOfPinning p) (hrank.le.trans hn)
    have hm : 0 < minorBound n := by unfold minorBound; positivity
    unfold eventualBound at hp
    omega
  have hdim : topologicalKrullDim C.X.left =
      (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) := by
    rw [hrank, ← hd]
    exact le_antisymm (topologicalKrullDim_le_finrank C) (finrank_kernel_cast_le_topologicalKrullDim C)
  have hz : center G ≤ SubgroupFunctor.range i := by
    rw [← maximalTorusCentralizer k G hG T i hi, torusCentralizer_eq_centralizer_range]
    exact SubgroupFunctor.center_le_centralizer _
  have : ConnectedSpace C.X.left := by
    apply connected_of_surj_components f.hom.hom.left.continuous
    apply SubgroupFunctor.connectedFamilies _ j f hrep
    rw [hf]
    intro x hx
    obtain ⟨z, hzc, hpath⟩ := Ngo.regularCentralizerPaths p hgood _ j hrep hdim x hx
    exact ⟨z, hz _ hzc, hpath⟩
  have hcl : IsClosedSubgroup f := IsClosedSubgroup.of_comp hj (hf.symm ▸ hi.2.1)
  exact of_not_not fun h => (dimension_lt_of_proper_closedSubgroup f hcl h).ne hd.symm

end Geometric

section Descent

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- In sufficiently large characteristic a toral element with minimal
Lie centralizer has its full scheme centralizer represented by a maximal torus. -/
theorem ToralWithMinimalKernel.regular (hG : IsConnectedReductive G)
    {x : Space G} (hx : ToralWithMinimalKernel x) (hdisc : lieDiscriminant k x ≠ 0)
    {n : ℕ} (hn : lieCentralizerDimension k x ≤ n) (hp : eventualBound n < ringChar k) :
    Regular G x := by
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨T, hT, i, hi, ⟨v, hv⟩, ht⟩ := hx
  have : Mono i.hom.hom := hi.2.1.mono_overHom
  have := hi.1.smooth
  have hdT : lieCentralizerDimension k x = Lie.dimension T.toGrp := by
    unfold lieCentralizerDimension
    rw [← RegularGeneric.elementCentralizerLie_eq_ker x, ht,
      LinearMap.finrank_range_of_inj (targetMapLinear_injective i k)]
    rfl
  obtain ⟨C, j, hj, hc⟩ := elementCentralizer_isClosedRepresentable G x.toMul
  have : IsAffineHom C.X.hom := hc.isAffineHom
  have : LocallyOfFiniteType C.X.hom := hc.locallyOfFiniteType
  have : Mono j.hom.hom := hj.1
  have hdC : lieCentralizerDimension k x = Lie.dimension C := by
    unfold lieCentralizerDimension
    rw [← RegularGeneric.elementCentralizerLie_eq_ker x, elementCentralizerLie,
      SubgroupFunctor.lie_eq_range _ _ j hj, LinearMap.finrank_range_of_inj
        (targetMapLinear_injective j k)]
    rfl
  let f := elementCentralizerTorusFactor j hj i ⟨v, hv⟩
  have hf : f ≫ j = i := elementCentralizerTorusFactor_comp j hj i ⟨v, hv⟩
  let K := AlgebraicClosure k
  let b := algebraBaseMap k K
  let B := GroupScheme.baseChange b
  let U := (CommGroupScheme.baseChange b).obj T
  have hU : IsMaximalTorus (T := U) (B.map i) :=
    (maximalTorusBaseChange k K G T i hi.1 hi.2.1).mp hi
  have hGK : IsConnectedReductive (B.obj G) := hG.baseChange_toAlgebraicClosure
  have : IsAffineHom (B.obj G).X.hom := hGK.isAffineHom
  have : IsAffineHom U.toGrp.X.hom := hU.2.1.isAffineHom
  have : IsAffineHom (B.obj C).X.hom := TorusExistence.isAffineHom_baseChange K C
  have hUC : Lie.dimension (B.obj C) = Lie.dimension C :=
    TorusExistence.finrank_lieKernel_baseChange C K
  have hUT : Lie.dimension U.toGrp = Lie.dimension T.toGrp :=
    TorusExistence.finrank_lieKernel_baseChange T.toGrp K
  have hjK := elementCentralizer_isRepresentedBy_baseChange (K := K) x.toMul j hj
  rw [← hv, kernelFieldExtension_target] at hjK
  have hchar : ringChar k = ringChar K := Algebra.ringChar_eq k K
  have : IsIso (B.map f) :=
    isIso_torusFactor_of_dimension (n := n) hGK hU (kernelFieldExtension T.toGrp v)
      (IsClosedSubgroup.baseChange b hc) hjK (B.map f)
      (by rw [← Functor.map_comp, hf])
      (hUC.trans (hdC.symm.trans (hdT.trans hUT.symm)))
      ((hUT.trans hdT.symm).le.trans hn) (hchar ▸ hp)
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc k K
  have : IsIso f := isIso_of_baseChange b f
  refine ⟨hdisc, T, i, hi, hi.2.1.mono_overHom, ?_⟩
  rw [← hf]
  exact (SubgroupFunctor.range_iso_comp (asIso f) j).trans hj.2

end Descent

section Integral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (M : IntegralModel ↥𝒪[F] F G)

/-- Over the ordinary large-prime range, unit discriminant implies regular
semisimple reduction in the full centralizer convention. -/
theorem regularReduction_of_discriminantFactor (hM : IsReductive M.group)
    {x : Space G} (hx : x ∈ hyperspecialLattice M) (hr : Regular G x)
    {n : ℕ} (hn : lieCentralizerDimension F x ≤ n)
    (hp : eventualBound n < ringChar (LocalField.ResidueField F))
    (hu : lieDiscriminantFactor F x = 1) : RegularReduction M x hx := by
  have := hM.smooth
  have hG₀ : IsConnectedReductive M.specialFibre :=
    hM.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  have := hG₀.smooth
  obtain ⟨hd, hdisc⟩ := (hyperspecial_factor_eq_one_iff_dimension M x hx).mp hu
  exact (toralReduction_of_discriminantFactor M hM hx hr hu).regular hG₀ hdisc
    (hd.symm.le.trans hn) hp

theorem regularReduction_iff_discriminantFactor (hM : IsReductive M.group)
    {x : Space G} (hx : x ∈ hyperspecialLattice M) (hr : Regular G x)
    {n : ℕ} (hn : lieCentralizerDimension F x ≤ n)
    (hp : eventualBound n < ringChar (LocalField.ResidueField F)) :
    RegularReduction M x hx ↔ lieDiscriminantFactor F x = 1 :=
  ⟨discriminantFactor_of_regularReduction M hM hx hr,
    regularReduction_of_discriminantFactor M hM hx hr hn hp⟩

variable {K : Type u} [Field K] [Algebra F K] [IsSepClosure F K]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {D : OrdinaryData G H}

/-- The unit value on matching pairs at regular semisimple reduction. -/
def RegularReductionNormalization (D : OrdinaryData G H) : Prop :=
  ∀ y x, D.image y x → ∀ hx : x ∈ hyperspecialLattice M,
    RegularReduction M x hx → D.Δ y x = 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
/-- Identify the rank bound on the pinned quasi-split group with the bound
on the Lie centralizer dimension of any regular element. -/
theorem lieCentralizerDimension_eq_pinnedRank (hG : IsConnectedReductive G)
    (C : OrdinaryContext K G G H) {x : Space G} (hr : Regular G x) :
    lieCentralizerDimension F x = Module.finrank ℤ (cocharacterLattice C.pinS.toSplitPinning.torus) := by
  obtain ⟨T, i, hi, hrep⟩ := hr.2
  have := hG.smooth
  have := hi.2.1.isAffineHom
  have := hi.1.smooth
  have hK := (maximalTorusBaseChange F K G T i hi.1 hi.2.1).mp hi
  have := hK.2.1.isAffineHom
  let p := C.pinS.toSplitPinning
  have := p.isSplitTorus.isAffineHom
  exact (lieCentralizerDimension_eq_of_isRepresentedBy hrep).trans
    ((TorusExistence.finrank_lieKernel_baseChange T.toGrp K).symm.trans
      ((hK.lieDimension_eq p.isMaximalTorus p.isConnectedReductive).trans
        p.isSplitTorus.finrank_lieKernel_eq_cocharacter))

/-- In the rank and prime range of the ordinary unit identity the two
normalization conditions on the matching pairs agree. -/
theorem regularReductionNormalization_iff (hM : IsReductive M.group) (hD : OrdinaryGeometry C D)
    {n : ℕ} (hn : Module.finrank ℤ (cocharacterLattice C.pinS.toSplitPinning.torus) ≤ n)
    (hp : eventualBound n < ringChar (LocalField.ResidueField F)) :
    RegularReductionNormalization M D ↔
      ∀ y x, D.image y x → x ∈ hyperspecialLattice M → lieDiscriminantFactor F x = 1 →
        D.Δ y x = 1 := by
  constructor
  · intro hs y x hm hx hu
    obtain ⟨d⟩ := (hD.2.1 y x).mp hm
    have hG : IsConnectedReductive G :=
      (hM.isConnectedReductive_baseChange (Spec.algebraMap ↥𝒪[F] F)).of_iso M.genericIso.symm
    have hd := lieCentralizerDimension_eq_pinnedRank hG C d.X.regular
    exact hs y x hm hx (regularReduction_of_discriminantFactor M hM hx d.X.regular
      (hd.le.trans hn) hp hu)
  · exact fun hu _ _ hm hx hs => factor_of_regularReduction M hM hD hu hm hx hs

end Integral

end Langlands.Endoscopy.LieTrace
