import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGap
import Langlands.Representation.Exponents.GeometricLemmaNonconjugateExponentBound
import Langlands.Representation.Exponents.StandardUnitaryInducedJacquetNorms
import Langlands.Representation.Exponents.RepresentedParabolicFacetGeometry
import Langlands.GroupScheme.Rational.ParabolicSplitComponentCocharacter
import Langlands.GroupScheme.Rational.SemistandardSpectralDynamicCoverageProof
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Representation.Plancherel.ProductInducedDiscreteSeriesOrbit
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SquareIntegrableSemisimplicity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralSubgroupQuotientHaar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviDiscreteSeriesOrbitFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecayProof
import Langlands.Representation.Exponents.ScalarGeneralizedEigencharacterProof
import Langlands.Representation.Filtration.GeneralizedEigencharacterProof
import Langlands.Representation.Plancherel.RationalModerateGrowthUniformization

/-! # Proof of the nonconjugate induced Jacquet exponent gap -/

noncomputable section

universe u v uV

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands

section Generic

/-- A central exponent is a generalized eigencharacter of the restriction to the
center. -/
theorem isGeneralizedEigencharacter_center_of_isCentralExponent {H : Type*} [Group H]
    [TopologicalSpace H] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (χ : Subgroup.center H →* ℂˣ) (hχ : IsCentralExponent ρ χ) :
    IsGeneralizedEigencharacter (ρ.comp (Subgroup.center H).subtype) χ := by
  have hne : (generalizedCentralCharacterSpace ρ χ).toSubmodule ≠ ⊥ := by
    intro hzero
    exact hχ.2 (Subrepresentation.toSubmodule_injective hzero)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨n, hn⟩ := (mem_generalizedCentralCharacterSpace ρ χ w).mp hw
  exact (isGeneralizedEigencharacter_iff _ _).mpr ⟨n, w, hw0, fun c => hn c⟩

/-- A central exponent, read through a homomorphism with central values, is a generalized
eigencharacter of the representation read through that homomorphism. -/
theorem isGeneralizedEigencharacter_comp_of_isCentralExponent {H : Type*} [Group H]
    [TopologicalSpace H] {C : Type*} [Monoid C] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (j : C →* H) (hj : ∀ x, j x ∈ Subgroup.center H)
    (χ : Subgroup.center H →* ℂˣ) (hχ : IsCentralExponent ρ χ) :
    IsGeneralizedEigencharacter (ρ.comp j) (χ.comp (j.codRestrict _ hj)) := by
  have h := isGeneralizedEigencharacter_comp (j.codRestrict _ hj)
    (isGeneralizedEigencharacter_center_of_isCentralExponent ρ χ hχ)
  have hsub : (Subgroup.center H).subtype.comp (j.codRestrict _ hj) = j :=
    MonoidHom.ext fun _ => rfl
  rwa [MonoidHom.comp_assoc, hsub] at h

end Generic

end Langlands

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme Plancherel

section LiteralUntwisted

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P M U Q L V : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance literalUntwistedAmbientTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P) (hp : IsParabolicSubgroup p)
  (hl : IsRationalLeviSubgroup l) (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
  (hmul : IsIso (subgroupMultiplication l r))

/-- Inducing the pullback of a literal Levi representation to the actual Levi points is
equivalent to inducing the literal representation itself. -/
def literalLeviInductionEquiv (τ : SmoothRep.{0, u, v} ℂ (pointImage (l ≫ p))) :
    letI := leviPointTopology l hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ((leviInductionFunctor p l r hp hr hl hmul).obj
      (SmoothRep.pullback (leviPointsEquiv p l hp hl) τ)).representation.Equiv
      ((inductionFunctor p l r hp hr hl hmul).obj τ).representation := by
  let := leviPointTopology l hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  let e := leviPointsEquiv p l hp hl
  apply normalizedInductionEquivOfEquiv _ _
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ τ) ?_
  intro m
  ext w
  change τ.representation (e (e.symm m)) w = τ.representation m w
  rw [e.apply_symm_apply]

variable (q : Q ⟶ G) (lQ : L ⟶ Q) (rQ : V ⟶ Q) (hq : IsParabolicSubgroup q)
  (hlQ : IsRationalLeviSubgroup lQ) (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
  (hmulQ : IsIso (subgroupMultiplication lQ rQ))
  {A : CommGroupScheme (Spec (CommRingCat.of k))} (a : A.toGrp ⟶ L)

set_option maxHeartbeats 1200000 in
/-- The comparison of `literalLeviInductionEquiv` after normalized Jacquet restriction,
read on the split-component points of `L`. -/
def literalJacquetInductionComponentEquiv
    (τ : SmoothRep.{0, u, v} ℂ (pointImage (l ≫ p))) :
    letI := leviPointTopology l hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    Representation.Equiv
      ((((leviJacquetInductionFunctor p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ).obj
        (SmoothRep.pullback (leviPointsEquiv p l hp hl) τ)).ρ).comp (rationalPoints.map a))
      ((((jacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).obj
        ((inductionFunctor p l r hp hr hl hmul).obj τ)).representation).comp
          (splitComponentPointsMap (lQ ≫ q) a)) := by
  let := leviPointTopology l hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  let iE := SmoothRep.mkIso (literalLeviInductionEquiv p l r hp hl hr hmul τ)
  let E := SmoothRep.equivOfIso ((jacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).mapIso iE)
  let V₀ := (leviInductionFunctor p l r hp hr hl hmul).obj
    (SmoothRep.pullback (leviPointsEquiv p l hp hl) τ)
  refine Representation.Equiv.mk E.toLinearEquiv ?_
  intro t
  have ht := DFunLike.congr_fun (leviPointsEquiv_comp_map q lQ hq hlQ a) t
  change (leviPointsEquiv q lQ hq hlQ) (rationalPoints.map a t) =
    splitComponentPointsMap (lQ ≫ q) a t at ht
  change E.toIntertwiningMap.toLinearMap.comp
      (((jacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).obj V₀).representation
        ((leviPointsEquiv q lQ hq hlQ) (rationalPoints.map a t))) = _
  rw [ht]
  exact E.isIntertwining' (splitComponentPointsMap (lQ ≫ q) a t)

end LiteralUntwisted

end Langlands.Aubert.General.RepresentedParabolic

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open GroupScheme Aubert.General Plancherel Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

section Comparison

variable (p q : SemistandardSpectralIndex i)
  {P N Q V : GroupScheme (Spec (CommRingCat.of F))}
  (pp : P ⟶ G) (l : (chosenLeviModel p).scheme ⟶ P) (r : N ⟶ P)
  (hp : IsParabolicSubgroup pp) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
  (qq : Q ⟶ G) (lQ : (chosenLeviModel q).scheme ⟶ Q) (rQ : V ⟶ Q)
  (hq : IsParabolicSubgroup qq) (hlQ : IsRationalLeviSubgroup lQ)
  (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
  (hmulQ : IsIso (subgroupMultiplication lQ rQ))
  (eP : pointImage pp = parabolic p) (eM : pointImage (l ≫ pp) = levi p)
  (eU : pointImage (r ≫ pp) = radical p)
  (eMQ : pointImage (lQ ≫ qq) = levi q) (eUQ : pointImage (rQ ≫ qq) = radical q)
  {AL : CommGroupScheme (Spec (CommRingCat.of F))} (aL : AL.toGrp ⟶ (chosenLeviModel q).scheme)

/-- The rational points of a group scheme mapping to the Levi model of `q`, read in the
literal Levi `levi q`. -/
def componentLeviMap : rationalPoints AL.toGrp →* levi q :=
  (MulEquiv.subgroupCongr eMQ).toMonoidHom.comp (splitComponentPointsMap (lQ ≫ qq) aL)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
@[simp] theorem componentLeviMap_coe (x : rationalPoints AL.toGrp) :
    ((componentLeviMap q qq lQ eMQ aL x : levi q) : rationalPoints G) =
      rationalPoints.map (lQ ≫ qq) (rationalPoints.map aL x) := rfl

set_option maxHeartbeats 1600000 in
/-- The normalized Jacquet module along `radical q` of the representation induced from
`B'` on `levi p`, read on `A_L(F)`, is the represented `r_Q ∘ i_P` of the transport of
`B'` to the rational points of the Levi model of `p`. -/
def inducedJacquetComponentEquiv (B' : SmoothRep.{0, u, uV} ℂ (levi p)) :
    letI := leviPointTopology l hl
    haveI := leviPoints_nonarchimedeanGroup pp l hp hl
    Representation.Equiv
      ((((leviJacquetInductionFunctor pp l r hp hr hl hmul qq lQ rQ hq hrQ hlQ hmulQ).obj
        (SmoothRep.pullback (leviPointsEquiv pp l hp hl)
          (SmoothRep.pullback (subgroupCongrContinuous eM.symm).symm B'))).ρ).comp
            (rationalPoints.map aL))
      (((inducedJacquetModule p q B').representation).comp
        (componentLeviMap q qq lQ eMQ aL)) := by
  let := leviPointTopology l hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  let τ := SmoothRep.pullback (subgroupCongrContinuous eM.symm).symm B'
  let hrep := isSemidirectDecomposition_pointImage pp l r hp.isClosedSubgroup hr hmul
  let hUrep := isClosed_pointImage_comp pp r hp.isClosedSubgroup hr.1.isClosedSubgroup
  let E₁ := literalJacquetInductionComponentEquiv pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ
    hmulQ aL τ
  let eInd := (normalizedInductionSubgroupCongrEquiv (decomposition p) (isClosed_radical p)
    hrep hUrep eP.symm eM.symm eU.symm B').symm
  let ρ := (normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj B'
  let E₂ := Cohomology.HyperextAbutment.equivComp
    (SmoothRep.equivOfIso ((jacquetFunctor qq lQ rQ hq hrQ hlQ hmulQ).mapIso
      (SmoothRep.mkIso eInd))) (splitComponentPointsMap (lQ ≫ qq) aL)
  let E₃ := normalizedJacquetComponentCongrEquiv
    (isClosed_pointImage_comp qq rQ hq.isClosedSubgroup hrQ.1.isClosedSubgroup)
    (pointImage_le_normalizer qq lQ rQ hrQ)
    (isClosed_radical q) (decomposition q).levi_le_normalizer
    eUQ eMQ (splitComponentPointsMap (lQ ≫ qq) aL) (componentLeviMap q qq lQ eMQ aL) rfl ρ
  exact (E₁.trans E₂).trans E₃

set_option maxHeartbeats 1600000 in
include r hp hl hr hmul hq hlQ hrQ hmulQ eP eM eU eUQ in
/-- **Strictness for one representation.** Let `B'` be a representation of `levi p` square
integrable modulo the split component of the Levi model of `p`. Along a nonconjugate
semistandard Levi `levi q` of at most the same relative rank, presented by `Q = LU` with
`L` the Levi model of `q`, `Q` the parabolic of a cocharacter `λ` of `G`, and `λ = mu_L`
through a split component `A_L` of `L`, every generalized eigencharacter `χ` of `A_L(F)`
on the normalized Jacquet module of the induced representation satisfies
`|χ(mu_L(t))| < 1` whenever `t^n → 0`. -/
theorem norm_cocharacterPoints_lt_one_of_inducedJacquet
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hle : l ≫ pp = (chosenLeviModel p).inclusion)
    (hleQ : lQ ≫ qq = (chosenLeviModel q).inclusion)
    (hrank : haveI := (chosenLeviModel p).reductive.isAffineHom
      haveI := (chosenLeviModel q).reductive.isAffineHom
      relativeRootRank (semistandardLeviSplitTorus q (chosenLeviModel q).represents) ≤
        relativeRootRank (semistandardLeviSplitTorus p (chosenLeviModel p).represents))
    (hnc : ¬ WavePacketPairing.LevisConjugate p q)
    {lam : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hlamL : SubgroupFunctor.range (lQ ≫ qq) = Dynamic.centralizer lam)
    (hlamU : SubgroupFunctor.range (rQ ≫ qq) = Dynamic.unipotent lam)
    (haL : IsSplitComponent aL) (muL : cocharacterLattice AL)
    (hmuL : CommGroupScheme.groupHom muL ≫ aL ≫ lQ ≫ qq = lam)
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : A.toGrp ⟶ (chosenLeviModel p).scheme) (ha : IsSplitComponent a)
    [((chosenLeviModel p).splitCenter a).Normal]
    [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter a)) [mu.IsHaarMeasure]
    (B' : SmoothRep.{0, u, uV} ℂ (levi p))
    (hB' : IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter a)
      ((chosenLeviModel p).splitCenter_le_center a ha) B'.representation mu)
    (χ : rationalPoints AL.toGrp →* ℂˣ)
    (hχ : IsGeneralizedEigencharacter
      (((inducedJacquetModule p q B').representation).comp
        (componentLeviMap q qq lQ eMQ aL)) χ)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0)) :
    ‖(χ (CocharacterUniformizer.cocharacterPoints F AL muL t) : ℂ)‖ < 1 := by
  have := hl.isConnectedReductive.isAffineHom
  have : IsAffine (chosenLeviModel p).scheme.X.left := isAffine_of_isAffineHom (chosenLeviModel p).scheme.X.hom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace pp l hp hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  let mP := chosenLeviModel p
  let eTot : rationalPoints mP.scheme ≃ₜ* levi p :=
    (leviPointsEquiv pp l hp hl).trans (subgroupCongrContinuous eM)
  let σ := SmoothRep.pullback (leviPointsEquiv pp l hp hl)
    (SmoothRep.pullback (subgroupCongrContinuous eM.symm).symm B')
  -- the split component of the Levi model of `p`, inside its rational points
  let B : Subgroup (rationalPoints mP.scheme) := (rationalPoints.map a).range
  have hB : B ≤ Subgroup.center (rationalPoints mP.scheme) :=
    ha.isCentralSplitTorus.isCentral.range_le_center
  have : B.Normal := B.normal_of_le_center hB
  have hAB : B.map eTot.toMulEquiv.toMonoidHom = mP.splitCenter a := by
    have he : eTot.toMulEquiv.toMonoidHom = mP.pointHomeomorph.toMulEquiv.toMonoidHom := by
      apply MonoidHom.ext
      intro m
      apply Subtype.ext
      change rationalPoints.map (l ≫ pp) m = rationalPoints.map mP.inclusion m
      rw [hle]
    rw [he]
    rfl
  let φ := quotientContinuousMulEquiv eTot (mP.splitCenter a) B hAB
  let : MeasurableSpace (rationalPoints mP.scheme ⧸ B) := borel _
  have : BorelSpace (rationalPoints mP.scheme ⧸ B) := ⟨rfl⟩
  let μH : Measure (rationalPoints mP.scheme ⧸ B) := mu.map φ.symm
  have hμ : μH.map φ = mu := by
    simp only [μH]
    rw [Measure.map_map (map_continuous φ).measurable (map_continuous φ.symm).measurable]
    have hid : (φ ∘ φ.symm : _ → _) = id := funext fun x => φ.apply_symm_apply x
    rw [hid, Measure.map_id]
  have hSI₁ : IsSquareIntegrableModCentralSubgroup B hB
      (B'.representation.comp eTot.toMonoidHom) μH :=
    (isSquareIntegrableModCentralSubgroup_comp_iff eTot (mP.splitCenter a)
      (mP.splitCenter_le_center a ha) B hB hAB mu μH hμ B'.representation).mpr hB'
  have : T2Space (rationalPoints mP.scheme) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space F mP.scheme
  have : SecondCountableTopology (rationalPoints mP.scheme) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable F mP.scheme mP.reductive
  have hclosed : IsClosed (B : Set (rationalPoints mP.scheme)) := by
    have h := RepresentedParabolic.isClosed_pointImage a ha.1.1.2
    convert h using 1
  have : CompactSpace (Subgroup.center (rationalPoints mP.scheme) ⧸
      B.subgroupOf (Subgroup.center (rationalPoints mP.scheme))) :=
    compactSpace_center_quotient_splitComponent mP.reductive ha
  let : MeasurableSpace (rationalPoints mP.scheme ⧸
    Subgroup.center (rationalPoints mP.scheme)) := borel _
  have : BorelSpace (rationalPoints mP.scheme ⧸
    Subgroup.center (rationalPoints mP.scheme)) := ⟨rfl⟩
  let haar : Measure (rationalPoints mP.scheme ⧸ Subgroup.center (rationalPoints mP.scheme)) :=
    Measure.haar
  have hσ : IsSquareIntegrableModCenter σ.representation haar :=
    ((centralSubgroupCoefficientLpComparison (rationalPoints mP.scheme) B hB hclosed μH haar _
      (B'.representation.comp eTot.toMonoidHom)).2).mp hSI₁
  have hχ' := (isGeneralizedEigencharacter_iff_of_equiv
    (inducedJacquetComponentEquiv p q pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ hmulQ eP eM eU
      eMQ eUQ aL B') χ).mpr hχ
  obtain ⟨n, _, zs, _, D, hD⟩ := representedGeometricLemma.{u, uV} F G hG _ _ _ _ _ _
    pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ hmulQ
  have htM : IsMaximalSplitTorus (semistandardLeviSplitTorus p mP.represents ≫ l ≫ pp) := by
    rw [hle, semistandardLeviSplitTorus_comp]
    exact hi
  have htL : IsMaximalSplitTorus
      (semistandardLeviSplitTorus q (chosenLeviModel q).represents ≫ lQ ≫ qq) := by
    rw [hleQ, semistandardLeviSplitTorus_comp]
    exact hi
  have hnc' : ∀ g : rationalPoints G,
      (pointImage (l ≫ pp)).map (MulAut.conj g).toMonoidHom ≠ pointImage (lQ ≫ qq) := by
    intro g hg
    apply hnc
    refine ⟨g, ?_⟩
    rw [← eM, ← eMQ]
    exact hg
  exact norm_cocharacterPoints_lt_one_of_isGluedFrom D hD hlamL hlamU haL muL hmuL
    (semistandardLeviSplitTorus p mP.represents)
    (semistandardLeviSplitTorus q (chosenLeviModel q).represents) htM htL hrank hnc'
    haar σ hσ χ hχ' t ht

set_option maxHeartbeats 1600000 in
include r hp hl hr hmul rQ hq hlQ hrQ hmulQ eP eM eU eUQ in
/-- **Finitely many exponent norms over a unitary orbit.** For an irreducible admissible
representation `τ₀` of `levi p` and a point `t₀` of `A_L(F)`, a fixed finite set contains
`|χ(t₀)|` for every generalized eigencharacter `χ` of `A_L(F)` on the normalized Jacquet
module of the representation induced from any `B'` equivalent to a twist of `τ₀` by a
unitary unramified character. -/
theorem exists_finite_inducedJacquet_exponentNorms
    (hG : IsConnectedReductive G) (hle : l ≫ pp = (chosenLeviModel p).inclusion)
    (haL : IsSplitComponent aL)
    (τ0 : SmoothRep.{0, u, uV} ℂ (levi p)) (hirr : τ0.IsIrreducible) (hadm : τ0.IsAdmissible)
    (t0 : rationalPoints AL.toGrp) :
    ∃ R : Set ℝ≥0, R.Finite ∧
      ∀ (ψ0 : unitaryUnramifiedCharacters (chosenLeviModel p).normCharacters)
        (φ : levi p →* ℂˣ), (∀ m, φ m = ψ0.val m) →
        ∀ B' : SmoothRep.{0, u, uV} ℂ (levi p),
          B'.representation.Equiv (Langlands.twist φ τ0.representation) →
        ∀ χ : rationalPoints AL.toGrp →* ℂˣ,
          IsGeneralizedEigencharacter
            (((inducedJacquetModule p q B').representation).comp
              (componentLeviMap q qq lQ eMQ aL)) χ → ‖(χ t0 : ℂ)‖₊ ∈ R := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  let mP := chosenLeviModel p
  let eL := leviPointsEquiv pp l hp hl
  let c := (subgroupCongrContinuous eM.symm).symm
  let eTot : rationalPoints mP.scheme ≃ₜ* levi p := eL.trans c
  let σ := SmoothRep.pullback eL (SmoothRep.pullback c τ0)
  have hσadm : σ.IsAdmissible :=
    isAdmissible_comp_continuousMulEquiv _ eL
      (isAdmissible_comp_continuousMulEquiv τ0.representation c hadm)
  have hσirr : σ.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ eL).mpr
      ((isIrreducible_comp_continuousMulEquiv_iff τ0.representation c).mpr hirr)
  let R := unitaryInducedJacquetExponentNormSet pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ hmulQ
    (a := aL) σ t0
  refine ⟨R, unitaryInducedJacquetExponentNormSet_finite pp l r hp hl hr hmul qq lQ rQ hq hlQ
    hrQ hmulQ hG haL σ hσadm (SmoothRep.hasFiniteLength_of_isIrreducible hσirr) t0, ?_⟩
  intro ψ0 φ hφ B' e χ hχ
  have hpt : ∀ m : rationalPoints mP.scheme, mP.pointHomeomorph.symm (eTot m) = m := by
    intro m
    have hm : mP.pointHomeomorph m = eTot m := by
      apply Subtype.ext
      change rationalPoints.map mP.inclusion m = rationalPoints.map (l ≫ pp) m
      rw [hle]
    rw [← hm]
    exact mP.pointHomeomorph.symm_apply_apply m
  let ψ₁ : unramifiedCharacters
      (fun c : rationalCharacters mP.scheme => (rationalNormCharacters mP.scheme c).toMul) :=
    ⟨ψ0.val.comp (eTot : rationalPoints mP.scheme →ₜ* levi p), by
      show commonNormKernel _ ≤ (ψ0.val.comp (eTot : rationalPoints mP.scheme →ₜ* levi p)).toMonoidHom.ker
      intro m hm
      rw [mem_commonNormKernel] at hm
      have hm' : eTot m ∈ commonNormKernel mP.normCharacters := by
        rw [mem_commonNormKernel]
        intro c
        change (rationalNormCharacters mP.scheme c).toMul (mP.pointHomeomorph.symm (eTot m)) = 1
        rw [hpt m]
        exact hm c
      exact ψ0.2.1 hm'⟩
  have hψ₁ : ∀ m, ‖(ψ₁.val m : ℂ)‖ = 1 := fun m => ψ0.2.2 (eTot m)
  let E : (SmoothRep.pullback eL (SmoothRep.pullback c B')).representation.Equiv
      (σ.twist ψ₁.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ ψ₁)).representation := by
    refine Representation.Equiv.mk e.toLinearEquiv ?_
    intro m
    ext w
    have h1 := LinearMap.congr_fun (e.isIntertwining' (c (eL m))) w
    change e.toLinearEquiv (B'.representation (c (eL m)) w) =
      (ψ0.val (c (eL m)) : ℂ) • τ0.representation (c (eL m)) (e.toLinearEquiv w)
    rw [← hφ]
    exact h1
  let := leviPointTopology lQ hlQ
  let E₀ := SmoothRep.equivOfIso ((leviJacquetFunctor qq lQ rQ hq hrQ hlQ hmulQ).mapIso
    ((leviInductionFunctor pp l r hp hr hl hmul).mapIso (SmoothRep.mkIso E)))
  let E₁ := Cohomology.HyperextAbutment.equivComp E₀ (rationalPoints.map aL)
  have hχ₁ := (isGeneralizedEigencharacter_iff_of_equiv
    (inducedJacquetComponentEquiv p q pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ hmulQ eP eM eU
      eMQ eUQ aL B') χ).mpr hχ
  have hχ₂ : IsGeneralizedEigencharacter
      (((leviJacquetInductionFunctor pp l r hp hr hl hmul qq lQ rQ hq hrQ hlQ hmulQ).obj
        (σ.twist ψ₁.val.toMonoidHom (unramifiedCharacter_isOpen_ker _ ψ₁))).ρ.comp
          (rationalPoints.map aL)) χ :=
    (isGeneralizedEigencharacter_iff_of_equiv E₁ χ).mp hχ₁
  exact ⟨ψ₁, hψ₁, χ, hχ₂, rfl⟩

end Comparison

section Main

open Langlands.AlgebraicGeometry.PointTopology

local instance exponentGapModelAffineHom (p : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel p).scheme.X.hom :=
  (chosenLeviModel p).reductive.isAffineHom

local instance exponentGapModelFiniteType (p : SemistandardSpectralIndex i) :
    LocallyOfFiniteType (chosenLeviModel p).scheme.X.hom := by
  let := (chosenLeviModel p).reductive.smooth
  infer_instance

/-- Every Haar measure on `levi p ⧸ A_M(F)` is invariant under inversion: it is the image
of a Haar measure on the quotient of the rational points of the Levi model by its split
component, which is inversion invariant by unimodularity. -/
theorem isInvInvariant_splitCenterHaar (p : SemistandardSpectralIndex i)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ (chosenLeviModel p).scheme)
    (ha : IsSplitComponent a) [((chosenLeviModel p).splitCenter a).Normal]
    [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter a)) [mu.IsHaarMeasure] :
    mu.IsInvInvariant := by
  let mP := chosenLeviModel p
  let Bm : Subgroup (rationalPoints mP.scheme) := (rationalPoints.map a).range
  have hBm : Bm ≤ Subgroup.center _ := ha.isCentralSplitTorus.isCentral.range_le_center
  let := Bm.normal_of_le_center hBm
  let : MeasurableSpace (rationalPoints mP.scheme ⧸ Bm) := borel _
  have : BorelSpace (rationalPoints mP.scheme ⧸ Bm) := ⟨rfl⟩
  let φq : (rationalPoints mP.scheme ⧸ Bm) ≃ₜ* (levi p ⧸ mP.splitCenter a) :=
    quotientContinuousMulEquiv mP.pointHomeomorph (mP.splitCenter a) Bm rfl
  let muM : Measure (rationalPoints mP.scheme ⧸ Bm) := mu.map φq.symm
  have : muM.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map mu φq.symm
  have : muM.IsInvInvariant :=
    (rationalSplitCentralQuotientHaar_invariant mP.reductive a ha muM).2
  have h := WeylSections.isInvInvariant_map_continuousMulEquiv φq muM
  have hmap : muM.map φq = mu := by
    simp only [muM]
    rw [Measure.map_map (map_continuous φq).measurable (map_continuous φq.symm).measurable]
    have hid : (φq ∘ φq.symm : _ → _) = id := funext fun x => φq.apply_symm_apply x
    rw [hid, Measure.map_id]
  rw [hmap] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **The nonconjugate induced Jacquet exponent gap.** -/
theorem inducedJacquetExponentGap :
    InducedJacquetExponentGapStatement.{u, uV} (F := F) (i := i) := by
  intro hG hi p q rq hrank hnc A _ a ha _ _ _ mu _ π hπ t ht z hz
  let mP := chosenLeviModel p
  let mQ := chosenLeviModel q
  -- parabolic data: `p` from one defining cocharacter, `q` from `rq`
  let rp := CocharacterPresentation.ofCoverage hG semistandardSpectralDynamicCoverage hi p
  obtain ⟨P, N, pp, l, r, hp, hl, hr, hmul, hle, hPp, hPr⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rp.hom mP.inclusion mP.closed
      (mP.represents.2.trans rp.levi_eq.symm)
  obtain ⟨Q, V, qq, lQ, rQ, hq, hlQ, hrQ, hmulQ, hleQ, _, hQr⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rq.hom mQ.inclusion mQ.closed
      (mQ.represents.2.trans rq.levi_eq.symm)
  have eP : pointImage pp = parabolic p := by
    rw [pointImage_eq_range_carrier, hPp, rp.parabolic_eq]
  have eM : pointImage (l ≫ pp) = levi p := by
    rw [hle, pointImage_eq_range_carrier, mP.represents.2]
  have eU : pointImage (r ≫ pp) = radical p := by
    rw [pointImage_eq_range_carrier, hPr, rp.radical_eq]
  have eMQ : pointImage (lQ ≫ qq) = levi q := by
    rw [hleQ, pointImage_eq_range_carrier, mQ.represents.2]
  have eUQ : pointImage (rQ ≫ qq) = radical q := by
    rw [pointImage_eq_range_carrier, hQr, rq.radical_eq]
  have hlamL : SubgroupFunctor.range (lQ ≫ qq) = Dynamic.centralizer rq.hom := by
    rw [hleQ]
    exact mQ.represents.2.trans rq.levi_eq.symm
  have hrepQ : (Dynamic.centralizer rq.hom).IsRepresentedBy (lQ ≫ qq) := by
    rw [hleQ, rq.levi_eq]
    exact mQ.represents
  -- a split component of the Levi model of `q`, through which `rq` factors
  obtain ⟨AL, aL, haL⟩ := exists_isSplitComponent mQ.scheme
  obtain ⟨muL, hmuL⟩ := haL.exists_cocharacter_factor_of_dynamicCentralizer rq.hom hrepQ
  -- the point `z` is the image of `muL(t)` in the center of `levi q`
  have hcent : ∀ x, componentLeviMap q qq lQ eMQ aL x ∈ Subgroup.center (levi q) := by
    intro x
    have h0 := splitComponentPointsMap_mem_center (lQ ≫ qq) haL x
    rw [Subgroup.mem_center_iff] at h0 ⊢
    intro g
    obtain ⟨g', rfl⟩ := (MulEquiv.subgroupCongr eMQ).surjective g
    change (MulEquiv.subgroupCongr eMQ) g' * (MulEquiv.subgroupCongr eMQ)
        (splitComponentPointsMap (lQ ≫ qq) aL x) =
      (MulEquiv.subgroupCongr eMQ) (splitComponentPointsMap (lQ ≫ qq) aL x) *
        (MulEquiv.subgroupCongr eMQ) g'
    rw [← map_mul, ← map_mul, h0 g']
  let jC : rationalPoints AL.toGrp →* Subgroup.center (levi q) :=
    (componentLeviMap q qq lQ eMQ aL).codRestrict _ hcent
  let t0 := CocharacterUniformizer.cocharacterPoints F AL muL t
  have hjz : jC t0 = z := by
    apply Subtype.ext
    apply Subtype.ext
    change rationalPoints.map (lQ ≫ qq) (rationalPoints.map aL t0) =
      ((z : levi q) : rationalPoints G)
    rw [hz]
    have h1 := splitComponentPointsMap_cocharacterPoints qq lQ aL muL t
    rw [splitComponentPointsMap_val, hmuL] at h1
    exact h1
  have hχz : ∀ χ : Subgroup.center (levi q) →* ℂˣ, (χ.comp jC) t0 = χ z := by
    intro χ
    rw [MonoidHom.comp_apply, hjz]
  have hred : ∀ (B'' : SmoothRep.{0, u, uV} ℂ (levi p)) (χ : Subgroup.center (levi q) →* ℂˣ),
      IsCentralExponent (inducedJacquetModule p q B'').representation χ →
      IsGeneralizedEigencharacter
        (((inducedJacquetModule p q B'').representation).comp
          (componentLeviMap q qq lQ eMQ aL)) (χ.comp jC) := by
    intro B'' χ hχ
    exact isGeneralizedEigencharacter_comp_of_isCentralExponent
      (inducedJacquetModule p q B'').representation (componentLeviMap q qq lQ eMQ aL) hcent χ hχ
  -- strictness, for every square-integrable inducing representation
  have hC := mP.splitCenter_le_center a ha
  have hstrict : ∀ B'' : SmoothRep.{0, u, uV} ℂ (levi p),
      IsSquareIntegrableModCentralSubgroup (mP.splitCenter a) hC B''.representation mu →
      ∀ χ : Subgroup.center (levi q) →* ℂˣ,
        IsCentralExponent (inducedJacquetModule p q B'').representation χ →
        ‖(χ z : ℂ)‖ < 1 := by
    intro B'' hB'' χ hχ
    have h := norm_cocharacterPoints_lt_one_of_inducedJacquet p q pp l r hp hl hr hmul qq lQ rQ
      hq hlQ hrQ hmulQ eP eM eU eMQ eUQ aL hG hi hle hleQ hrank hnc hlamL hQr haL muL hmuL a ha
      mu B'' hB'' (χ.comp jC) (hred B'' χ hχ) t ht
    rwa [hχz] at h
  -- finiteness, over the orbit of `π` and over the orbit of its contragredient
  have hcof : CompactOpenCofinal (levi p) :=
    compactOpenCofinal_of_isClosed
      (isClosed_rationalPoint_subgroup F p.levi mP.inclusion mP.represents mP.closed)
  have : mu.IsInvInvariant := isInvInvariant_splitCenterHaar p a ha mu
  let πc := IrreducibleAdmissibleRep.contragredient hcof π
  obtain ⟨R1, hR1, hmem1⟩ := exists_finite_inducedJacquet_exponentNorms p q pp l r hp hl hr hmul
    qq lQ rQ hq hlQ hrQ hmulQ eP eM eU eMQ eUQ aL hG hle haL π.obj π.property.1 π.property.2 t0
  obtain ⟨R2, hR2, hmem2⟩ := exists_finite_inducedJacquet_exponentNorms p q pp l r hp hl hr hmul
    qq lQ rQ hq hlQ hrQ hmulQ eP eM eU eMQ eUQ aL hG hle haL πc.obj πc.property.1 πc.property.2
    t0
  let S : Set ℝ≥0 := {x | x ∈ R1 ∪ R2 ∧ (x : ℝ) < 1}
  have hS : S.Finite := (hR1.union hR2).subset fun x hx => hx.1
  have : Finite S := hS.to_subtype
  obtain ⟨r0, _, hr0, hr0S⟩ :=
    exists_lt_one_forall_le (fun x : S => ((x : ℝ≥0) : ℝ)) (fun x => x.2.2)
  have hfinal : ∀ χ : Subgroup.center (levi q) →* ℂˣ, ‖(χ z : ℂ)‖₊ ∈ R1 ∪ R2 →
      ‖(χ z : ℂ)‖ < 1 → ‖(χ z : ℂ)‖ ≤ r0 := by
    intro χ hmem hlt
    exact hr0S ⟨‖(χ z : ℂ)‖₊, hmem, hlt⟩
  refine ⟨r0, hr0, ?_⟩
  intro B χ hχ
  obtain ⟨ψ0, hψ0⟩ := B.property
  let φ := (unitaryUnramifiedInclusion mP.normCharacters ψ0).val.toMonoidHom
  have hφo : IsOpen (φ.ker : Set (levi p)) :=
    unramifiedCharacter_isOpen_ker mP.normCharacters
      (unitaryUnramifiedInclusion mP.normCharacters ψ0)
  have hcl : (Quotient.mk _ (IrreducibleAdmissibleRep.twist φ hφo π) :
      SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi p)) = Quotient.mk _ B.val := hψ0
  let iB := (irreducibleAdmissibleProperty (k := ℂ) (G := levi p)).ι.mapIso
    (Classical.choice (Quotient.exact hcl))
  have hSI : IsSquareIntegrableModCentralSubgroup (mP.splitCenter a) hC
      B.val.obj.representation mu :=
    unitaryOrbitRepresentative_isDiscreteSeries mP.normCharacters π (mP.splitCenter a) hC mu
      hπ B
  rcases hχ with hχ | hχ
  · have h1 := hmem1 ψ0 φ (fun _ => rfl) B.val.obj (SmoothRep.equivOfIso iB).symm (χ.comp jC)
      (hred _ χ hχ)
    rw [hχz] at h1
    exact hfinal χ (Or.inl h1) (hstrict _ hSI χ hχ)
  · have hSIc : IsSquareIntegrableModCentralSubgroup (mP.splitCenter a) hC
        B.val.obj.contragredient.representation mu :=
      IsSquareIntegrableModCentralSubgroup.smoothContragredient (mP.splitCenter a) hC mu hcof
        hSI
    let e2 := SmoothRep.equivOfIso (SmoothRep.contragredientIso iB ≪≫
      SmoothRep.contragredientTwistIso φ hφo π.obj)
    have h2 := hmem2 ψ0⁻¹ φ⁻¹ (fun _ => rfl) B.val.obj.contragredient e2 (χ.comp jC)
      (hred _ χ hχ)
    rw [hχz] at h2
    exact hfinal χ (Or.inr h2) (hstrict _ hSIc χ hχ)

end Main

end Langlands.HarishChandraSchwartz.RationalSemistandard
