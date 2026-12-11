import Langlands.Covering.CentralCoverIntertwiningDifferenceCompactChange
import Langlands.Covering.CentralCoverRegularConstantTermPolynomial
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof
import Langlands.Global.FinitePlaceIwasawaProof
import Langlands.Global.IntertwiningDifference.GoodCompact

/-! # Translation polynomials for regular standard constant terms -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M}
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}
  {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} {rho : MatrixRepresentation G (Fin N)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth}

variable (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hK : IsIwasawaCompact p K) (φ : E → ℂ)

/-- In the regular convergence region, each standard constant term of a covering
Eisenstein series satisfies a monic polynomial equation for left translation
in any lifted positive torus direction commuting with the target Levi. The
roots form a fixed finite family of nonvanishing entire functions. -/
def CoverStandardRegularConstantTermPolynomialStatement
    {F : Type u} [Field F] [NumberField F] {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
    {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
    [IsClosedImmersion (iV ≫ q).hom.hom.left] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
    {jU : parabolicUnipotentImage F p iU →* E}
    {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}
    {K : Subgroup (AdelicGroupPoints F G)} {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    {hcalc : AdelicDifferentialCommutator F G hsmooth} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left] (hA : IsSplitTorus A.toGrp)
    (hT : IsSplitTorus r.data.T.toGrp) (hK : IsIwasawaCompact p K) (φ : E → ℂ) : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
  ∀ (hl' : IsRationalLeviSubgroup l') (J : Set (characterLattice r.data.T)),
    J ⊆ simpleRelativeRoots r.data.i r.data.ν →
    SubgroupFunctor.range q = standardParabolic r.data.i r.data.ν J →
    SubgroupFunctor.range (l' ≫ q) = standardLevi r.data.i r.data.ν J →
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
  IsUnipotentLift π σ _ jV → IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
    (K.comap (ofInfinite F G).toMonoidHom) rho φ →
  ∀ (t : AdelicGroupPoints F r.data.T.toGrp),
    t ∈ PositiveRealTorus.intrinsicSubgroup F r.data.T →
    ∀ b : E, π b = map F r.data.T.toGrp G r.data.i t →
      (∀ (m' : AdelicGroupPoints F M') (g : E),
        π g = map F M' G (l' ≫ q) m' → Commute b g) →
      CoverRegularConstantTermPolynomialStatement (π := π) (σ := σ) r hA hT hK jV b
        (fun _ : Unit => φ)

set_option maxHeartbeats 1000000 in
theorem coverStandardRegularConstantTermPolynomial :
    CoverStandardRegularConstantTermPolynomialStatement (iU := iU) (l' := l') (π := π) (σ := σ)
      (jU := jU) (jV := jV) (rho := rho) (hcalc := hcalc) r hA hT hK φ := by
  classical
  intro hG hU hQ hV hl' J hJ hq hlq hπ hσ hjU hjV hmax hrho hφ t ht b hb hcent
  have hi := r.isCompatible.maximalSplit
  have hν := r.isCompatible.generic
  have hl := r.isCompatible.levi
  have hmulQ := hl'.isIso_subgroupMultiplication_of_radical hV
  let pr := leviRetraction l' iV hV.1.isNormal
  have hpr : l' ≫ pr = 𝟙 M' := levi_comp_leviRetraction l' iV hV.1.isNormal
  let : IsClosedImmersion (l' ≫ q).hom.hom.left :=
    hl'.isClosedSubgroup.comp (inferInstance : IsClosedImmersion q.hom.hom.left)
  have hrepL' : (standardLevi r.data.i r.data.ν J).IsRepresentedBy (l' ≫ q) :=
    ⟨Over.mono_of_mono_left _, hlq⟩
  let τ' := standardLeviTorusFactor r.data.i r.data.ν J hrepL'
  have hτ' : τ' ≫ l' ≫ q = r.data.i := standardLeviTorusFactor_comp _ _ _ hrepL'
  have hstr := Standard.parabolicStructure r.data.i r.data.ν hG hi hν ∅ (Set.empty_subset _)
  let : IsClosedImmersion (Standard.parabolicHom r.data.i r.data.ν ∅).hom.hom.left :=
    hstr.1.isClosedSubgroup
  let : IsAffine (Standard.parabolicScheme r.data.i r.data.ν ∅).X.left :=
    isAffine_of_isAffineHom (Standard.parabolicHom r.data.i r.data.ν ∅).hom.hom.left
  obtain ⟨K₀, hmax₀, hK₀, hinf⟩ := exists_iwasawaCompact_infinite_eq
    FinitePlaceGroupPoints.parabolicIwasawaStatement hG
    (Standard.parabolicHom r.data.i r.data.ν ∅) hstr.1
    (Standard.leviToParabolic r.data.i r.data.ν ∅) hstr.2.1 hmax
  have hord := standardParabolicOrder F G hG r.data.T r.data.i hi r.data.ν hν
  have hrange₀ := (Standard.isRepresentedBy_parabolicHom r.data.i r.data.ν ∅).2
  have hK₁ : IsIwasawaCompact p K₀ := hK₀.of_range_le (by
    rw [hrange₀, r.isCompatible.parabolic_eq]
    exact ((hord.1 ∅ r.data.J (Set.empty_subset _) r.isCompatible.subset_simpleRoots).1).mp
      (Set.empty_subset _))
  have hK₂ : IsIwasawaCompact q K₀ := hK₀.of_range_le (by
    rw [hrange₀, hq]
    exact ((hord.1 ∅ J (Set.empty_subset _) hJ).1).mp (Set.empty_subset _))
  have := r.finite_simpleRoots.to_subtype
  let asFinset (J₀ : Set (characterLattice r.data.T)) : Finset (SimpleRoot r.data.i r.data.ν) :=
    (Set.toFinite {α : SimpleRoot r.data.i r.data.ν | α.val ∈ J₀}).toFinset
  have hset (J₀ : Set (characterLattice r.data.T)) (hJ₀ : J₀ ⊆ simpleRelativeRoots r.data.i r.data.ν) :
      rootSet r.data.i r.data.ν (asFinset J₀) = J₀ := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      simpa only [Finset.mem_coe, asFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hβ
    · intro hα
      refine ⟨⟨α, hJ₀ hα⟩, ?_, rfl⟩
      simpa only [Finset.mem_coe, asFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hα
  let Pf := asFinset r.data.J
  let Qf := asFinset J
  have hPf := hset r.data.J r.isCompatible.subset_simpleRoots
  have hQf := hset J hJ
  have hp' : SubgroupFunctor.range p = standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Pf) := by
    rw [hPf, r.isCompatible.parabolic_eq]
  have hlp' : SubgroupFunctor.range (l ≫ p) = standardLevi r.data.i r.data.ν
      (rootSet r.data.i r.data.ν Pf) := by
    rw [hPf, r.isCompatible.levi_eq]
  have hq' : SubgroupFunctor.range q = standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf) := by
    rw [hQf, hq]
  have hlq' : SubgroupFunctor.range (l' ≫ q) = standardLevi r.data.i r.data.ν
      (rootSet r.data.i r.data.ν Qf) := by
    rw [hQf, hlq]
  obtain ⟨_, _, CM, cs, hcs⟩ := relativeWeylCoxeter F G hG r.data.T r.data.i hi r.data.ν hν
  obtain ⟨I, hI, representatives, hrep, hpos⟩ :=
    eisensteinDoubleCosets F G hG r.data.T r.data.i hi r.data.ν hν Pf Qf
  let : Fintype I := Fintype.ofFinite I
  choose S hS using fun j : I => exists_standardSummand hG hi hν Pf Qf hp' hl hlp' hU hq' hl' hlq'
    hV hK₀ cs hcs (representatives j)
    (isMinimal_of_positive cs hcs Pf Qf (representatives j) (hpos j).1 (hpos j).2)
  have hrangeP : SubgroupFunctor.range p =
      SubgroupFunctor.range (Standard.parabolicHom r.data.i r.data.ν (rootSet r.data.i r.data.ν Pf)) := by
    rw [hp', (Standard.isRepresentedBy_parabolicHom r.data.i r.data.ν _).2]
  have hrangeQ : SubgroupFunctor.range q =
      SubgroupFunctor.range (Standard.parabolicHom r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf)) := by
    rw [hq', (Standard.isRepresentedBy_parabolicHom r.data.i r.data.ν _).2]
  have hrep' : IsDoubleCosetRepresentatives F q p fun j => (S j).w := by
    simp only [hS]
    rw [IsDoubleCosetRepresentatives, rationalImage_eq_of_range_eq q _ hrangeQ,
      rationalImage_eq_of_range_eq p _ hrangeP]
    exact hrep
  obtain ⟨B, cut, hcut, hTwist⟩ := coverEisensteinFiniteCompactCutoffs F G P M U p iU l K K₀ hK hK₁
    hmax hmax₀ hinf E π σ jU hπ hσ hjU rho hsmooth hcalc φ hφ
  let ψ : B → E → ℂ := fun z => cut z.val
  have hψ (z : B) : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K₀.comap (ofInfinite F G).toMonoidHom) rho (ψ z) := hcut z.val z.property
  obtain ⟨R₁, degree, roots, hne, hdiff, hann⟩ :=
    coverRegularConstantTermPolynomial r hA hT hG hU hQ hV hmulQ hπ hσ hjU hjV hK₁ hK₂ hmax₀
      rho hsmooth hcalc hrho ψ hψ ht hb hcent pr hpr τ' hτ' S hrep'
  choose R₂ hR₂ using fun z : B => coverEisensteinRegularContinuity F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K₀ hK₁ rho (ψ z) (hψ z).2.1.1 (hψ z).1 (hψ z).2.2.2.2
  let R : ℝ := max R₁ (∑ z : B, |R₂ z|)
  refine ⟨R, degree, roots, hne, hdiff, fun lam hlam _ => ?_⟩
  have hreg₁ : r.IsRegularParameter hA hT R₁ lam :=
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left _ _) hlam
  have hreg₂ (z : B) : r.IsRegularParameter hA hT (R₂ z) lam :=
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |R₂ z|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ z)).trans (le_max_right _ _))) hlam
  let coef (z : B) := Complex.exp (complexParameterPairing F P lam z.val)
  have hTw (e : E) : parameterTwist hK π φ lam e =
      ∑ z : B, coef z * parameterTwist hK₁ π (ψ z) lam e := by
    rw [hTwist lam e, ← Finset.sum_coe_sort B]
  have hE : eisensteinSeries hK π σ φ lam =
      fun x => ∑ z : B, coef z * eisensteinSeries hK₁ π σ (ψ z) lam x :=
    funext fun x => coverEisensteinSeries_eq_finset_sum_of_twist Finset.univ coef φ ψ lam hK hK₁
      hTw x (fun z _ => ((hR₂ z lam (hreg₂ z)).2 x).of_norm)
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iV ≫ q))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q)
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  have hCT : coverSubgroupConstantTerm (iV ≫ q) jV (eisensteinSeries hK π σ φ lam) =
      fun x => ∑ z : B, coef z * coverSubgroupConstantTerm (iV ≫ q) jV (eisensteinSeries hK₁ π σ (ψ z) lam) x := by
    funext x
    rw [hE]
    exact coverSubgroupConstantTerm_finset_sum Finset.univ coef (fun z => eisensteinSeries hK₁ π σ (ψ z) lam)
      (iV ≫ q) jV x (fun z _ => integrable_coverSubgroupConstantTermIntegrand (iV ≫ q) hjV
        (eisensteinSeries_leftRationalInvariant hK₁ hσ hjU (hψ z).1 hl hU lam)
        (hR₂ z lam (hreg₂ z)).1 x)
  rw [hCT]
  simpa only [one_mul] using
    IsCoverTranslationPolynomialSolution.mul_sum Finset.univ (ratio := fun _ => 1) (fun _ => rfl)
      coef (fun z _ => hann lam hreg₁ z)

end Langlands.Covering.CentralCover
