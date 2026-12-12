import Langlands.Covering.CentralCoverWeightedCuspidalValues
import Langlands.Covering.CentralCoverEisensteinCompactCutoffs
import Langlands.Covering.CentralCoverIntertwiningRangeTransport
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicEisensteinStandardizationReduction
import Langlands.Global.FinitePlaceIwasawaProof
import Langlands.Global.IntertwiningDifference.GoodCompact

/-! Analytic cuspidal equations for Eisenstein series in an arbitrary parabolic presentation. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Aubert.General.RationalPointFamily

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hG : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hG) (φ : E → ℂ)

attribute [local instance] StandardParabolicFamily.closedU StandardParabolicFamily.affineU
  StandardParabolicFamily.isClosedImmersion_p

local notation "PI" => ComplexCharacterParameter F P
local notation "Growth[" R "," L "]" => UniformGrowthFrechetSpace hG hcalc rho π σ hN hrho R L
local notation "value[" R "," L "]" => UniformGrowthFrechetSpace.toFun hG hcalc rho π σ hN hrho R L
local notation "Ki" => K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Aligned parabolic presentations give the same covering Eisenstein series after
restricting the parameter. -/
theorem coverEisensteinSeries_restrict_range {P' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P'.X.left] {p' : P' ⟶ G} [IsClosedImmersion p'.hom.hom.left]
    (hK' : IsIwasawaCompact p' K) (f : P' ⟶ P) (hf : f ≫ p = p')
    (hrange : SubgroupFunctor.range p' = SubgroupFunctor.range p) (lam : PI) :
    eisensteinSeries hK π σ φ lam = eisensteinSeries hK' π σ φ (parameterRestrict f lam) := by
  have hRat : parabolicRationalSubgroup F p = parabolicRationalSubgroup F p' := by
    unfold parabolicRationalSubgroup
    rw [← rationalImage_eq_map, ← rationalImage_eq_map, rationalImage_eq_of_range_eq _ _ hrange]
  have hTwist := coverParameterTwist_restrict_of_comp_eq hK hK' π f hf φ lam
  let series (H : Subgroup (rationalSubgroup F G)) (tw : E → ℂ) (y : E) :=
    ∑' x : LeftCosetSpace H, tw (σ (Quotient.out x) * y)
  change series (parabolicRationalSubgroup F p) (parameterTwist hK π φ lam) =
    series (parabolicRationalSubgroup F p') (parameterTwist hK' π φ (parameterRestrict f lam))
  rw [hRat, hTwist]

/-- The cuspidal equations are analytic on every uniform-growth space. At sufficiently
regular parameters the actual Eisenstein series gives their inhomogeneous values and
the homogeneous equations have zero automorphic kernel. -/
def CoverEisensteinCuspidalRowsStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹LocallyOfFiniteType G.X.hom›;
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hσ
  have := hjU
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU → IsMaximalCompactSubgroup F G K →
  IsCoverAutomorphicFunctionOn hG hcalc π (parabolicCoverSubgroup σ iU l jU) Ki rho φ →
  ∃ R₀ : ℝ, ∀ (n : ℕ) (e : (Fin n → ℂ) →ₗ[ℂ] PI) (W : TopologicalSpace.Opens (Fin n → ℂ))
    (R : ℝ) (L : Subgroup E), 0 ≤ R →
    ∃ (Ix : Type v) (eqn : Ix → W → Growth[R,L] →L[ℂ] ℂ) (rhs : Ix → W → ℂ),
      IsAnalyticSystem 𝓘(ℂ, Fin n → ℂ) eqn rhs ∧
      ∀ q : W, r.IsRegularParameter hA hT R₀ (e q) →
        (∀ f : Growth[R,L], value[R,L] f = eisensteinSeries hK π σ φ (e q) →
          f ∈ systemSolutions eqn rhs q) ∧
        ∀ f : Growth[R,L], IsCoverAutomorphicFunctionOn hG hcalc π σ.range Ki rho (value[R,L] f) →
          (∀ i, eqn i q f = 0) → f = 0

set_option maxHeartbeats 10000000 in
theorem coverEisensteinCuspidalRows : CoverEisensteinCuspidalRowsStatement hK r hA hT hπ hσ hjU rho hN
    hrho hG hcalc φ := by
  intro hRed hU hKmax hφ
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hRed r.data.i r.isCompatible.maximalSplit
    r.data.ν r.isCompatible.generic
  let Idx := StandardIndex F G fam.i fam.ν
  let I : Idx := ⟨r.data.J, r.isCompatible.subset_simpleRoots⟩
  let rI := fam.rootPresentation I
  let hA' := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  have hiFam : fam.i = r.data.i := rfl
  have hiI : rI.data.i = r.data.i := rfl
  let wOrig : Fintype (relativeWeylGroup r.data.i) := inferInstance
  let : Fintype (relativeWeylGroup fam.i) := hiFam.symm ▸ wOrig
  let : Fintype (relativeWeylGroup rI.data.i) := hiI.symm ▸ wOrig
  let : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := rI.mono_groupHom_f
  let hT' := fam.maximalSplit.isSplitSubtorus.1
  have hpI := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hpRange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p :=
    (fam.isCompatible I).parabolic_eq.trans r.isCompatible.parabolic_eq.symm
  let eP := hpI.sourceIsoOfRangeEq r.isCompatible.parabolic.isClosedSubgroup hpRange
  have heP : eP.hom ≫ p = fam.p I := hpI.sourceIsoOfRangeEq_hom_comp r.isCompatible.parabolic.isClosedSubgroup hpRange
  let restrict := parameterRestrict (F := F) eP.hom
  have hTransport (R₀ : ℝ) (lam : PI) (h : r.IsRegularParameter hA hT R₀ lam) :
      rI.IsRegularParameter hA' hT' R₀ (restrict lam) := by
    have he := eisensteinRegularityParabolicTransport F G P M (fam.P I) (fam.M I) r.data.T A (fam.A I)
      r.data.i r.data.ν r.data.J r.data.f (fam.f I) p l a (fam.p I) (fam.l I) (fam.a I)
      r.isCompatible (fam.isCompatible I) hA hA' hT hRed eP.hom heP R₀ lam
    exact he.mpr h
  obtain ⟨j⟩ := nonempty_coverStandardRadicalLifts fam hπ hσ
  let jI := j.representedRadicalLift I
  have hjI := j.isLift_representedRadicalLift I
  have hUrange : SubgroupFunctor.range (fam.iU I ≫ fam.p I) = SubgroupFunctor.range (iU ≫ p) :=
    (IsUnipotentRadical.range_comp_eq_of_iso eP heP hU.1 (fam.isUnipotentRadical I).1).symm
  have hUle : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I)) ≤
      parabolicUnipotentImage F p iU := by rw [hUrange]; exact le_rfl
  let : LocallyOfFiniteType (fam.U I).X.hom :=
    (show IsClosedSubgroup (fam.iU I ≫ fam.p I) from fam.closedU I).locallyOfFiniteType
  have hLift : jI = jU.comp (Subgroup.inclusion hUle) :=
    unipotentLift_eq_of_le hπ (fam.iU I ≫ fam.p I) (fam.isUnipotentRadical I).1.isUnipotent hUle hjI.lift hjU.lift
  have hLrange : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p) :=
    (fam.isCompatible I).levi_eq.trans r.isCompatible.levi_eq.symm
  have hSub : parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI ≤ parabolicCoverSubgroup σ iU l jU := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      rw [hLift]
      exact Subgroup.mem_sup_left ⟨_, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      change x.val ∈ rationalImage F (fam.l I ≫ fam.p I) at hx
      rw [rationalImage_eq_of_range_eq _ _ hLrange] at hx
      exact Subgroup.mem_sup_right ⟨x, hx, rfl⟩
  have hφStd : IsCoverAutomorphicFunctionOn hG hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI)
      Ki rho φ := ⟨fun x hx => hφ.1 x (hSub hx), hφ.2⟩
  let B₀ : Idx := ⟨∅, empty_subset _⟩
  let Bcut := fam.indexOfSimpleRoots ∅
  have hB : Bcut = B₀ := Subtype.ext (by
    ext x; change (∃ α ∈ (∅ : Finset (SimpleRoot fam.i fam.ν)), α.val = x) ↔ x ∈ (∅ : Set _); simp)
  obtain ⟨K', hK'max, hK'₀, hInf⟩ := exists_iwasawaCompact_infinite_eq
    FinitePlaceGroupPoints.parabolicIwasawaStatement hRed (fam.p B₀) (fam.isCompatible B₀).parabolic
    (fam.l B₀) (fam.isCompatible B₀).levi hKmax
  have hK'I := hK'₀.of_range_le ((fam.le_iff_range_le B₀ I).mp (empty_subset _))
  have hK'cut : IsIwasawaCompact (fam.p Bcut) K' := by rw [hB]; exact hK'₀
  have hKI := hK.of_range_eq hpRange.symm
  have hArch : Ki = K'.comap (ofInfinite F G).toMonoidHom := by
    rw [hKmax.comap_ofInfinite_eq_map_infinite, hK'max.comap_ofInfinite_eq_map_infinite, hInf]
  obtain ⟨S, cut, hCut, hTwist⟩ := coverEisensteinFiniteCompactCutoffs F G (fam.P I) (fam.M I) (fam.U I)
    (fam.p I) (fam.iU I) (fam.l I) K K' hKI hK'I hKmax hK'max hInf E π σ jI hπ hσ hjI rho hG hcalc φ hφStd
  let ψ (c : S) := cut c.val
  let weight (c : S) (lam : ComplexCharacterParameter F (fam.P I)) :=
    Complex.exp (complexParameterPairing F (fam.P I) lam c.val)
  have hWeight (c : S) (n : ℕ) (e : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F (fam.P I)) :
      Differentiable ℂ (fun z => weight c (e z)) :=
    ((complexParameterPairingAt (fam.P I) c.val).comp e).toContinuousLinearMap.differentiable.cexp
  let s (J : Idx) := Classical.choice (nonempty_coverPositiveSplitSection fam hπ (π := π) J)
  obtain ⟨Rvalue, data, m, rhs, hdiff, hValue⟩ := coverWeightedCuspidalValues j hπ hσ s hK'I rho hN hrho hG hcalc
    ψ weight hK'max hK'cut (fun c => hCut c.val c.property) hWeight
  obtain ⟨Runiq, hUniq⟩ := coverCuspidalTranslationUniqueness j hπ hσ s data m rho hG hcalc
  have hConv (c : S) := coverEisensteinRegularContinuity F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) rI hA' hT' hRed (fam.isUnipotentRadical I)
    E π σ jI hπ hσ hjI K' hK'I rho (ψ c) (hCut c.val c.property).2.1.1
    (hCut c.val c.property).1 (hCut c.val c.property).2.2.2.2
  choose Rc hRc using hConv
  let Rconv := ∑ c : S, |Rc c|
  have hRcLe (c : S) : Rc c ≤ Rconv := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun c => |Rc c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))
  let R₀ := max Rconv (max Rvalue Runiq)
  have hSeries (lam : PI) (hreg : r.IsRegularParameter hA hT R₀ lam) :
      eisensteinSeries hK π σ φ lam = ∑ c : S, weight c (restrict lam) •
        eisensteinSeries hK'I π σ (ψ c) (restrict lam) := by
    let la := restrict lam
    have hreg' := hTransport R₀ lam hreg
    have h1 := coverEisensteinSeries_restrict_range (π := π) (σ := σ) hK φ hKI eP.hom heP hpRange lam
    refine h1.trans ?_
    funext x
    have he := coverEisensteinSeries_eq_finset_sum_of_twist (π := π) (σ := σ) S
      (fun v => Complex.exp (complexParameterPairing F (fam.P I) la v)) φ cut la hKI hK'I (hTwist la) x (by
        intro v hv
        exact ((hRc ⟨v, hv⟩ la (ParabolicRootPresentation.IsRegularParameter.mono rI hA' hT'
          ((hRcLe ⟨v, hv⟩).trans (le_max_left _ _)) hreg')).2 x).of_norm)
    refine he.trans ?_
    rw [← Finset.sum_coe_sort S (fun v => Complex.exp (complexParameterPairing F (fam.P I) la v) *
      eisensteinSeries hK'I π σ (cut v) la x), Finset.sum_apply]
    rfl
  refine ⟨R₀, fun n e W R L hR => ?_⟩
  let e' := restrict.comp e
  obtain ⟨Ix, ix, eqn, hEq, hEval, hInt⟩ := coverCuspidalHomogeneousRows hπ hσ rho s j data m hG hcalc
    hN hrho R L hR e' W
  let c (i : Ix) (q : W) := rhs (ix i) (e' q)
  have hVal : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun q : W => q.val) :=
    (contMDiff_subtype_val (U := W) (n := 1)).mdifferentiable one_ne_zero
  refine ⟨Ix, eqn, c, ⟨hEq.1, ?_⟩, fun q hreg => ⟨?_, ?_⟩⟩
  · intro i functional
    exact ((functional.differentiable.comp (hdiff (ix i) n e')).mdifferentiable.comp hVal).mdifferentiableOn
  · intro f hf i
    rw [hEval i q f, hf, hSeries (e q) hreg]
    exact hValue (e' q) (ParabolicRootPresentation.IsRegularParameter.mono rI hA' hT'
      ((le_max_left Rvalue Runiq).trans (le_max_right _ _)) (hTransport R₀ (e q) hreg)) (ix i)
  · intro f hf hzero
    apply UniformGrowthFrechetSpace.toFun_injective hG hcalc rho π σ hN hrho R L
    change value[R,L] f = (0 : E → ℂ)
    refine hUniq (e' q) (ParabolicRootPresentation.IsRegularParameter.mono rI hA' hT'
      ((le_max_right Rvalue Runiq).trans (le_max_right _ _)) (hTransport R₀ (e q) hreg))
      hN hrho hK'max hK'₀ (value[R,L] f) (hArch ▸ hf) ?_
    intro J H hH psi hpsi hcus
    let test : CoverCuspidalLeviTest (fam := fam) hσ rho J := ⟨H, hH, psi, hpsi, hcus⟩
    refine ⟨fun y => hInt J test y f, fun b => funext fun y => ?_⟩
    let z : CoverCuspidalProbe (fam := fam) hσ rho := ⟨J, test, b, y⟩
    have he := (hEval (ix.symm z) q f).symm.trans (hzero (ix.symm z))
    rw [ix.apply_symm_apply] at he
    exact he

end Langlands.Covering.CentralCover
