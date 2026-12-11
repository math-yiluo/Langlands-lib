import Langlands.Covering.CentralCoverEisensteinStandardFamilyComparison
import Langlands.Covering.CentralCoverEisensteinFamilyCompactChange
import Langlands.Covering.CentralCoverEisensteinFamilyConjugateCompact
import Langlands.Covering.CentralCoverEisensteinFamilySourceRange
import Langlands.Covering.CentralCoverEisensteinFamilyTargetRange
import Langlands.Covering.CentralCoverEisensteinFamilyConjugateTarget
import Langlands.Covering.CentralCoverIntertwiningRightLevi
import Langlands.Covering.CentralCoverUnipotentLift
import Langlands.Global.AdelicEisensteinRegularComparisonPassage
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace
open Langlands.Aubert.General.RationalPointFamily

universe u v w z

private theorem inducingSubgroup_le_of_ranges {F : Type u} [Field F] [NumberField F]
    {G P₁ M₁ U₁ P₂ M₂ U₂ : GroupScheme (Spec (CommRingCat.of F))}
    {p₁ : P₁ ⟶ G} {iU₁ : U₁ ⟶ P₁} {l₁ : M₁ ⟶ P₁}
    {p₂ : P₂ ⟶ G} {iU₂ : U₂ ⟶ P₂} {l₂ : M₂ ⟶ P₂}
    [IsAffine U₂.X.left] [LocallyOfFiniteType U₂.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E]
    {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
    {j₁ : parabolicUnipotentImage F p₁ iU₁ →* E} {j₂ : parabolicUnipotentImage F p₂ iU₂ →* E}
    (hπ : IsFiniteCentralCovering π) (hj₁ : IsUnipotentLift π σ _ j₁) (hj₂ : IsUnipotentLift π σ _ j₂)
    (hUni : IsUnipotent U₂)
    (hU : SubgroupFunctor.range (iU₂ ≫ p₂) = SubgroupFunctor.range (iU₁ ≫ p₁))
    (hM : SubgroupFunctor.range (l₂ ≫ p₂) = SubgroupFunctor.range (l₁ ≫ p₁)) :
    parabolicCoverSubgroup σ iU₂ l₂ j₂ ≤ parabolicCoverSubgroup σ iU₁ l₁ j₁ := by
  have hAle : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU₂ ≫ p₂)) ≤
      parabolicUnipotentImage F p₁ iU₁ := by rw [hU]; exact le_rfl
  have hEq := unipotentLift_eq_of_le hπ (iU₂ ≫ p₂) hUni hAle hj₂.lift hj₁.lift
  apply sup_le
  · rintro _ ⟨x, rfl⟩
    rw [hEq]
    exact Subgroup.mem_sup_left ⟨_, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    change x.val ∈ rationalImage F (l₂ ≫ p₂) at hx
    rw [rationalImage_eq_of_range_eq _ _ hM] at hx
    exact Subgroup.mem_sup_right ⟨x, hx, rfl⟩

section Transport

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation q l' a')
  [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
  [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
  (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
  (proj : Q ⟶ M') (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hKQ : IsIwasawaCompact q K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

omit [IsTopologicalGroup E] in
private theorem familyComparison_of_rightLevi
    (y : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M.X)
    (hW : IsWeylConjugation p l q l' n c) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ _ jU)
    (hcmp : CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' r' hA' hT' proj
      (n * (y ≫ (l ≫ p).hom.hom)) (c ≫ (M.innerIso y).inv) hK hKQ π σ jU jV rho hsmooth hcalc) :
    CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' r' hA' hT' proj n c
      hK hKQ π σ jU jV rho hsmooth hcalc := by
  intro Ix _ φ b Db hφ hb EP DP hEP hEPreg Jx _ ψ coeff Dc hψ hcoeff hMreg R
  obtain ⟨T, hTreg⟩ := hMreg
  have hop (i : Ix) := (coverIntertwiningRightLeviRepresentative F G P M U Q M' V p iU l q iV l'
    proj n c y hW r.isCompatible.levi hU E π σ jU jV hσ hjU K hK hKQ (φ i) (hφ i).1).2.2
  obtain ⟨m, e, O, hO, hne, hEq⟩ := hcmp φ b Db hφ hb EP DP hEP hEPreg ψ coeff Dc hψ hcoeff
    ⟨T, fun lam hlam g => by simp only [hop]; exact hTreg lam hlam g⟩ R
  exact ⟨m, e, O, hO, hne, fun x hx => by
    simpa only [weylParameter_comp_innerIso_inv] using hEq x hx⟩

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineP StandardParabolicFamily.affineU StandardParabolicFamily.closedU
  StandardParabolicFamily.isClosedImmersion_p

set_option maxHeartbeats 15000000 in
private theorem familyComparison_of_standard
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV) (hProj : l' ≫ proj = 𝟙 M')
    (hw : IsWeylConjugation p l q l' n c) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
    (hKmax : IsMaximalCompactSubgroup F G K) (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' r' hA' hT' proj n c
      hK hKQ π σ jU jV rho hsmooth hcalc := by
  classical
  let fam := r.standardFamily hG
  let I := r.standardIndex hG
  let rI := fam.rootPresentation I
  let hAI := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
  let hTstd := fam.maximalSplit.isSplitSubtorus.1
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _
    (hG.finite_relativeWeylGroup _ fam.maximalSplit)
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := rI.mono_groupHom_f
  obtain ⟨j⟩ := nonempty_coverStandardRadicalLifts fam hπ hσ
  let jI := j.representedRadicalLift I
  have hjI := j.isLift_representedRadicalLift I
  obtain ⟨K₀, hK₀max, hK₀min, _⟩ := fam.exists_goodCompact Langlands.Geometry.Building.bruhatTitsAvailability
  obtain ⟨s, hCsmax, hInf⟩ := exists_archimedeanConjugate_infinite_eq hG hKmax hK₀max
  let B₀ : StandardIndex F G fam.i fam.ν := ⟨∅, empty_subset _⟩
  have hB : fam.indexOfSimpleRoots ∅ = B₀ := Subtype.ext (by
    ext x
    change (∃ α ∈ (∅ : Finset (SimpleRoot fam.i fam.ν)), α.val = x) ↔ x ∈ (∅ : Set _)
    simp)
  have hK₀cut : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K₀ := hB.symm ▸ hK₀min
  have hK₀I : IsIwasawaCompact (fam.p I) K₀ :=
    hK₀min.of_range_le ((fam.le_iff_range_le B₀ I).mp (empty_subset _))
  have hpRange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p :=
    (fam.isCompatible I).parabolic_eq.trans r.isCompatible.parabolic_eq.symm
  have hK₀p := hK₀I.of_range_eq hpRange
  have hK₀q := fam.isIwasawaCompact_of_presentation hK₀min r'
  have hCsp := hK₀p.conjInv (ofInfinite F G s)
  have hCsq := hK₀q.conjInv (ofInfinite F G s)
  apply coverEisensteinFamilyCompactChange r hA hT r' hA' hT' proj n c hK hKQ hCsp hCsq
    (π := π) (σ := σ) jU jV rho hN hrho hsmooth hcalc hG hU r'.isCompatible.parabolic hV
    (r'.isCompatible.levi.isIso_subgroupMultiplication_of_radical hV) hw hπ hσ hjU hjV hKmax hCsmax hInf
  apply coverEisensteinFamilyConjugateCompact r hA hT r' hA' hT' proj n c hK₀p hK₀q s hCsp hCsq
    (π := π) (σ := σ) jU jV rho hN hsmooth hcalc hπ hG
  have hPI : IsClosedSubgroup (fam.p I) := (fam.isCompatible I).parabolic.isClosedSubgroup
  have hPp : IsClosedSubgroup p := r.isCompatible.parabolic.isClosedSubgroup
  let eP := hPI.sourceIsoOfRangeEq hPp hpRange
  have heP : eP.hom ≫ p = fam.p I := hPI.sourceIsoOfRangeEq_hom_comp hPp hpRange
  have hLI : IsClosedSubgroup (fam.l I ≫ fam.p I) := (fam.isCompatible I).levi.isClosedSubgroup.comp hPI
  have hLp : IsClosedSubgroup (l ≫ p) := r.isCompatible.levi.isClosedSubgroup.comp hPp
  have hML : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p) :=
    (fam.isCompatible I).levi_eq.trans r.isCompatible.levi_eq.symm
  let eM := hLp.sourceIsoOfRangeEq hLI hML.symm
  have heM : eM.hom ≫ fam.l I ≫ fam.p I = l ≫ p := hLp.sourceIsoOfRangeEq_hom_comp hLI hML.symm
  have hkey : eM.hom ≫ fam.l I ≫ eP.hom = l := by
    let := hPp.mono
    have : Mono p.hom.hom := Over.mono_of_mono_left _
    have : Mono p := (Grp.forget _).mono_of_mono_map (f := p) this
    rw [← cancel_mono p]
    simpa only [Category.assoc, heP] using heM
  have hUR : SubgroupFunctor.range (fam.iU I ≫ fam.p I) = SubgroupFunctor.range (iU ≫ p) :=
    (IsUnipotentRadical.range_comp_eq_of_iso eP heP hU.1 (fam.isUnipotentRadical I).1).symm
  let : LocallyOfFiniteType (fam.U I).X.hom :=
    (show IsClosedSubgroup (fam.iU I ≫ fam.p I) from fam.closedU I).locallyOfFiniteType
  have hSubP := inducingSubgroup_le_of_ranges hπ hjU hjI (fam.isUnipotentRadical I).1.isUnipotent hUR hML
  let cI := c ≫ eM.hom
  have hwI : IsWeylConjugation (fam.p I) (fam.l I) q l' n cI := by
    let : IsIso c := hw.isIso
    refine ⟨inferInstanceAs (IsIso (c ≫ eM.hom)), ?_⟩
    change (c ≫ eM.hom) ≫ fam.l I ≫ fam.p I = _
    rw [Category.assoc, heM]
    exact hw.comp_eq
  have hRegP (R : ℝ) (lam : ComplexCharacterParameter F P) :
      rI.IsRegularParameter hAI hTstd R (parameterRestrict eP.hom lam) → r.IsRegularParameter hA hT R lam := by
    convert (eisensteinRegularityParabolicTransport F G P M (fam.P I) (fam.M I) r.data.T A (fam.A I)
      r.data.i r.data.ν r.data.J r.data.f (fam.f I) p l a (fam.p I) (fam.l I) (fam.a I)
      r.isCompatible (fam.isCompatible I) hA hAI hT hG eP.hom heP R lam).mp using 1
    apply Eq.to_iff
    congr 1
    exact Subsingleton.elim _ _
  have hWP (lam : ComplexCharacterParameter F P) :
      weylParameter (fam.l I) cI proj (parameterRestrict eP.hom lam) = weylParameter l c proj lam := by
    change parameterRestrict (proj ≫ cI ≫ fam.l I) (parameterRestrict eP.hom lam) =
      parameterRestrict (proj ≫ c ≫ l) lam
    rw [← LinearMap.comp_apply, ← Langlands.Global.parameterRestrict_comp,
      show (proj ≫ cI ≫ fam.l I) ≫ eP.hom = proj ≫ c ≫ l by simp only [cI, Category.assoc, hkey]]
  apply coverEisensteinFamilySourceRange r hA hT rI hAI hTstd r' hA' hT' proj n c cI eP
    hK₀p hK₀I hK₀q π σ jU jI jV rho hsmooth hcalc heP hpRange.symm hUR.symm hSubP hRegP hWP
  obtain ⟨ζ, _, hPζ, hMζ⟩ := r'.isCompatible.realization
  have hroot := relativeRootSystem F G hG fam.T fam.i fam.maximalSplit
  obtain ⟨g, J₀, ζ₁, hζ₁, hPg, hMg, _, _⟩ :=
    exists_simultaneousStandardConjugate_of_dynamicRealization smoothMaximalSplitTorusConjugacy hG
      fam.maximalSplit hroot fam.generic q l' (CommGroupScheme.groupHom ζ ≫ r'.data.i) hPζ hMζ
  let J : StandardIndex F G fam.i fam.ν := ⟨J₀, hζ₁.1⟩
  let rJ := fam.rootPresentation J
  let hAJ := (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
  let : Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := rJ.mono_groupHom_f
  let qg := q ≫ (G.innerIso g).hom
  let rg := r'.compAmbientIso (G.innerIso g)
  let jJ := j.representedRadicalLift J
  have hjJ := j.isLift_representedRadicalLift J
  let : IsIso (G.innerIso g).hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (G.innerIso g))).hom)
  let : IsClosedImmersion qg.hom.hom.left := inferInstanceAs (IsClosedImmersion (q.hom.hom.left ≫ (G.innerIso g).hom.hom.hom.left))
  let : IsClosedImmersion (iV ≫ qg).hom.hom.left := by
    have hx : IsClosedImmersion ((iV ≫ q) ≫ (G.innerIso g).hom).hom.hom.left :=
      inferInstanceAs (IsClosedImmersion ((iV ≫ q).hom.hom.left ≫ (G.innerIso g).hom.hom.hom.left))
    simpa only [qg, Category.assoc] using hx
  let : Mono rg.data.i.hom.hom.left := inferInstanceAs (Mono (r'.data.i.hom.hom.left ≫ (G.innerIso g).hom.hom.hom.left))
  let : Fintype (relativeWeylGroup rg.data.i) := @Fintype.ofFinite _
    (hG.finite_relativeWeylGroup _ rg.isCompatible.maximalSplit)
  let : Mono (CommGroupScheme.groupHom rg.data.f).hom.hom.left :=
    inferInstanceAs (Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left)
  obtain ⟨hK₀g, _⟩ := eisensteinConjugateParabolicHeight F G Q q g K₀ hK₀q
  obtain ⟨jVg, hjVg⟩ := (hπ.existsUnique_parabolicUnipotentLift hσ rg.isCompatible.parabolic hV).exists
  apply coverEisensteinFamilyConjugateTarget rI hAI hTstd r' hA' hT' proj n g cI hK₀I hK₀q hK₀g
    π σ jI jV jVg rho hsmooth hcalc hwI (fam.isUnipotentRadical I) hV r'.isCompatible.levi hπ hσ hjI hjV hjVg
  have hqRange : SubgroupFunctor.range qg = SubgroupFunctor.range (fam.p J) :=
    hPg.trans (fam.isCompatible J).parabolic_eq.symm
  have hK₀J := hK₀g.of_range_eq hqRange
  have hPJ : IsClosedSubgroup (fam.p J) := (fam.isCompatible J).parabolic.isClosedSubgroup
  have hQg : IsClosedSubgroup qg := inferInstanceAs (IsClosedImmersion qg.hom.hom.left)
  let eQ := hPJ.sourceIsoOfRangeEq hQg hqRange.symm
  have heQ : eQ.hom ≫ qg = fam.p J := hPJ.sourceIsoOfRangeEq_hom_comp hQg hqRange.symm
  have hLJ : IsClosedSubgroup (fam.l J ≫ fam.p J) := (fam.isCompatible J).levi.isClosedSubgroup.comp hPJ
  have hLg : IsClosedSubgroup (l' ≫ qg) := r'.isCompatible.levi.isClosedSubgroup.comp hQg
  have hMr : SubgroupFunctor.range (l' ≫ qg) = SubgroupFunctor.range (fam.l J ≫ fam.p J) :=
    hMg.trans (fam.isCompatible J).levi_eq.symm
  let eL := hLg.sourceIsoOfRangeEq hLJ hMr
  have heL : eL.hom ≫ fam.l J ≫ fam.p J = l' ≫ qg := hLg.sourceIsoOfRangeEq_hom_comp hLJ hMr
  have hVr : SubgroupFunctor.range (iV ≫ qg) = SubgroupFunctor.range (fam.iU J ≫ fam.p J) :=
    IsUnipotentRadical.range_comp_eq_of_iso eQ heQ hV.1 (fam.isUnipotentRadical J).1
  let : LocallyOfFiniteType (fam.U J).X.hom :=
    (show IsClosedSubgroup (fam.iU J ≫ fam.p J) from fam.closedU J).locallyOfFiniteType
  have hSubQ := inducingSubgroup_le_of_ranges hπ hjVg hjJ (fam.isUnipotentRadical J).1.isUnipotent hVr.symm hMr.symm
  let : IsAffine V.X.left := ‹IsAffine V.X.left›
  let : LocallyOfFiniteType V.X.hom := by let := hV.1.smooth; infer_instance
  have hIncl : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ qg)) ≤
      parabolicUnipotentImage F (fam.p J) (fam.iU J) := by rw [hVr]; exact le_rfl
  have hLift := unipotentLift_eq_of_le hπ (iV ≫ qg) hV.1.isUnipotent hIncl
    (isUnipotentLift_coverRepresentedRadicalLift iV jVg hjVg).lift hjJ.lift
  have hLiftCompat (x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ qg)))
      (y : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)))
      (h : x.val = y.val) : coverRepresentedRadicalLift iV jVg x = coverRepresentedRadicalLift (fam.iU J) jJ y := by
    rw [hLift]
    exact congrArg jJ (Subtype.ext h)
  let cJ := eL.inv ≫ cI
  let projJ := eQ.hom ≫ proj ≫ eL.hom
  have hkeyQ : fam.l J ≫ eQ.hom = eL.inv ≫ l' := by
    let := hQg.mono
    have : Mono qg.hom.hom := Over.mono_of_mono_left _
    have : Mono qg := (Grp.forget _).mono_of_mono_map (f := qg) this
    rw [← cancel_mono qg]
    simp only [Category.assoc]
    rw [heQ, ← heL, Iso.inv_hom_id_assoc]
  have hProjJ : fam.l J ≫ projJ = 𝟙 (fam.M J) := by
    change fam.l J ≫ eQ.hom ≫ proj ≫ eL.hom = _
    rw [← Category.assoc, hkeyQ, Category.assoc, reassoc_of% hProj, Iso.inv_hom_id]
  have hwg : IsWeylConjugation (fam.p I) (fam.l I) qg l' (g * n) cI :=
    ⟨hwI.isIso, by simpa only [qg, Category.assoc, innerIso_mul_inv, Iso.hom_inv_id_assoc] using hwI.comp_eq⟩
  have hwJ : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (g * n) cJ := by
    let : IsIso cI := hwI.isIso
    refine ⟨inferInstanceAs (IsIso (eL.inv ≫ cI)), ?_⟩
    change (eL.inv ≫ cI) ≫ fam.l I ≫ fam.p I = fam.l J ≫ fam.p J ≫ (G.innerIso (g * n)).inv
    rw [Category.assoc, hwg.comp_eq]
    rw [← reassoc_of% heL, Iso.inv_hom_id_assoc]
  have hWQ (lam : ComplexCharacterParameter F (fam.P I)) :
      weylParameter (fam.l I) cJ projJ lam = parameterRestrict eQ.hom (weylParameter (fam.l I) cI proj lam) := by
    change parameterRestrict (projJ ≫ cJ ≫ fam.l I) lam =
      parameterRestrict eQ.hom (parameterRestrict (proj ≫ cI ≫ fam.l I) lam)
    rw [show projJ ≫ cJ ≫ fam.l I = eQ.hom ≫ proj ≫ cI ≫ fam.l I by
      simp only [projJ, cJ, Category.assoc, Iso.hom_inv_id_assoc], Langlands.Global.parameterRestrict_comp,
      LinearMap.comp_apply]
  have hRegQ := rootPresentationRegularityComparison F G Q M' (fam.P J) (fam.M J) A' (fam.A J) qg l' a'
    rg (fam.p J) (fam.l J) (fam.a J) rJ hA' hT' hAJ hTstd hG eQ.hom heQ hqRange hMr
  apply coverEisensteinFamilyTargetRange rI hAI hTstd rg hA' hT' rJ hAJ hTstd proj projJ (g * n) cI cJ eQ
    hK₀I hK₀g hK₀J π σ jI jVg jJ rho hsmooth hcalc heQ hqRange hVr hLiftCompat hSubQ hRegQ hWQ
  obtain ⟨y, eT, heT⟩ := weylTorusAlignment F G (fam.P I) (fam.M I) (fam.P J) (fam.M J) (fam.A I)
    (fam.A J) (fam.p I) (fam.l I) (fam.a I) rI (fam.p J) (fam.l J) (fam.a J) rJ (g * n) cJ hwJ
  let n₀ := (g * n) * (y ≫ (fam.l I ≫ fam.p I).hom.hom)
  have hn₀inv : n₀⁻¹ ∈ normalizerPoints fam.i := by
    refine ⟨CommGroupScheme.isoOfGroupIso eT, ?_⟩
    change fam.i ≫ (G.innerIso n₀⁻¹).hom = eT.hom ≫ fam.i
    rwa [innerIso_inv_hom]
  have hn₀ : n₀ ∈ normalizerPoints fam.i := (normalizerPoints fam.i).inv_mem_iff.mp hn₀inv
  have hw₀ := hwJ.mul_right_levi y
  let : Finite (SimpleRoot fam.i fam.ν) :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).to_subtype
  obtain ⟨LI, hLI⟩ := fam.exists_rootSet_eq I
  obtain ⟨LJ, hLJ⟩ := fam.exists_rootSet_eq J
  have hIr : SubgroupFunctor.range (fam.l I ≫ fam.p I) = standardLevi fam.i fam.ν (rootSet fam.i fam.ν LI) := by
    rw [hLI]
    exact (fam.isCompatible I).levi_eq
  have hJr : SubgroupFunctor.range (fam.l J ≫ fam.p J) = standardLevi fam.i fam.ν (rootSet fam.i fam.ν LJ) := by
    rw [hLJ]
    exact (fam.isCompatible J).levi_eq
  obtain ⟨y', n', hn', hIJ, hJI⟩ := standardWeylRepresentative F G (fam.P I) (fam.M I) (fam.P J)
    (fam.M J) fam.T fam.i fam.ν LI LJ (fam.p I) (fam.l I) (fam.p J) (fam.l J) hG fam.maximalSplit
    fam.generic hIr hJr ⟨n₀, hn₀⟩ _ hw₀
  let c₀ := cJ ≫ ((fam.M I).innerIso y).inv
  let c' := c₀ ≫ ((fam.M I).innerIso y').inv
  have hw' := hw₀.mul_right_levi y'
  rw [← hn'] at hw'
  apply familyComparison_of_rightLevi rI hAI hTstd rJ hAJ hTstd projJ (g * n) cJ hK₀I hK₀J π σ
    jI jJ rho hsmooth hcalc y hwJ (fam.isUnipotentRadical I) hσ hjI
  apply familyComparison_of_rightLevi rI hAI hTstd rJ hAJ hTstd projJ n₀ c₀ hK₀I hK₀J π σ
    jI jJ rho hsmooth hcalc y' hw₀ (fam.isUnipotentRadical I) hσ hjI
  rw [← hn']
  refine coverEisensteinStandardFamilyComparison j hπ hσ hK₀I hK₀J hK₀cut n' c' projJ rho hN hrho hsmooth hcalc
    hProjJ hw' ?_ ?_ hK₀max
  · intro α hα
    rw [← hLJ]
    exact hIJ α (hLI ▸ hα)
  · intro α hα
    rw [← hLI]
    exact hJI α (hLJ ▸ hα)

end Transport

set_option maxHeartbeats 6000000 in
/-- The regular target comparison for a single inducing section on an arbitrary
finite central covering. -/
theorem coverEisensteinFunctionalEquationRegularComparison :
    CoverEisensteinFunctionalEquationRegularComparisonStatement.{u, v} := by
  intro F _ _ G P M U Q M' V A A' _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ a' r' _ _ _ hA' hT'
    proj n c hG hU hV hProj hw E _ _ _ π σ jU jV hπ hσ hjU hjV K hK hKQ N d rho hsmooth hcalc φ hKmax hrho
    hφ EP DP hEP hEPreg k ψ coeff Dc hψ hcoeff hMreg R
  have hEmbedding : ∃ (N' : ℕ) (rho' : MatrixRepresentation G (Fin N')), 0 < N' ∧ IsClosedSubgroup rho' ∧
      ∀ (Γ : Subgroup E) (Ki : Subgroup (InfiniteAdelicGroupPoints F G)) (f : E → ℂ),
        IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Ki rho f →
        IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Ki rho' f := by
    rcases Nat.eq_zero_or_pos N with hZero | hN
    · subst hZero
      obtain ⟨N', rho', hN', hrho', _⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
      have hsub := subsingleton_adelicGroupPoints_of_rank_zero' rho hrho
      refine ⟨N', rho', hN', hrho', fun Γ Ki f hf => ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩⟩
      obtain ⟨C, hC, e, hCbound⟩ := hf.2.2.2.2
      let B := C * Langlands.Global.RepresentationGrowth.adelicSourceNorm F G rho 1 ^ e
      refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), 0, fun g => ?_⟩
      rw [Real.rpow_zero, mul_one]
      have hg := hCbound g
      rw [hsub.elim (π g) 1] at hg
      exact hg.trans (le_max_left _ _)
    · exact ⟨N, rho, hN, hrho, fun _ _ _ hf => hf⟩
  obtain ⟨N', rho', hN', hrho', hTransfer⟩ := hEmbedding
  have cmp : CoverFamilyRegularComparison.{u, v, 0, 0} iU l r hA hT iV l' r' hA' hT' proj n c
      hK hKQ π σ jU jV rho' hsmooth hcalc := familyComparison_of_standard r hA hT r' hA' hT' proj n c hK hKQ π σ jU jV
    rho' hsmooth hcalc hG hU hV hProj hw hπ hσ hjU hjV hKmax hN' hrho'
  classical
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hEP 1).1
  obtain ⟨Rp, hp⟩ := hEPreg
  obtain ⟨Rm, hm⟩ := hMreg
  exact cmp (Ix := Fin 1) (fun _ => φ) (fun _ _ => 1) univ (fun _ => hTransfer _ _ _ hφ)
    (fun _ => Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const 1) EP DP hEP
    ⟨Rp, fun lam hlam g => by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hp lam hlam]⟩
    ψ coeff Dc (fun i => hTransfer _ _ _ (hψ i)) hcoeff
    ⟨Rm, fun lam hlam g => by simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hm lam hlam g]⟩ R

/-- Bernstein and Lapid Theorem 2.3(4) for finite central coverings over number fields. -/
theorem coverEisensteinFunctionalEquation : CoverEisensteinFunctionalEquationStatement.{u, v} :=
  coverEisensteinFunctionalEquationRegularComparisonReduction coverEisensteinFunctionalEquationRegularComparison

end Langlands.Covering.CentralCover
