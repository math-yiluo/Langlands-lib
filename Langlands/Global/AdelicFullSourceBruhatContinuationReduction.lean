import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement
import Langlands.Global.AdelicEisensteinWeakBruhatReduction
import Langlands.Global.AdelicFullSourceBruhatSummandEisenstein
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement
import Langlands.Global.AdelicRelativeBruhatRegularPatch
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicCuspidalTestAlgebra
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction

/-! # Reduction of the continuation of the full-source Bruhat summands

The continuation of the full-source summands of the standard Bruhat expansion of the constant
term of an Eisenstein series (`EisensteinFullSourceBruhatContinuationStatement`; Lapid 2011,
Proposition 4 and (12)) follows from the finite expansion of intertwining operators on
square-integrable induced forms (`IntertwiningSquareIntegrableExpansionStatement`) and the
imaginary-axis continuation of relative Eisenstein series
(`RelativeEisensteinImaginaryContinuationStatement`). -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

/-- The continuation of the full-source Bruhat summands follows from the finite expansion of
intertwining operators on square-integrable induced forms and the imaginary-axis continuation
of relative Eisenstein series. -/
def FullSourceBruhatContinuationReductionStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
    RelativeEisensteinImaginaryContinuationStatement →
    EisensteinFullSourceBruhatContinuationStatement

namespace StandardParabolicFamily.NestedLeviParabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J)

/-- The relative series is linear over a finite index type when the relative series of each
summand is absolutely summable at every argument. -/
theorem relativeEisensteinSeries_fintype_sum_mul {κ : Type} [Fintype κ]
    (f : κ → AdelicGroupPoints F G → ℂ) (β : κ → ℂ)
    (hs : ∀ i, t.HasSummableRelativeSeries (f i)) :
    t.relativeEisensteinSeries (fun y => ∑ i, β i * f i y) =
      fun g => ∑ i, β i * t.relativeEisensteinSeries (f i) g := by
  funext g
  unfold relativeEisensteinSeries
  calc
    _ = ∑' c : t.RelativeCosets, ∑ i, β i * f i
        (((c.out : rationalImage F (fam.p J)) : AdelicGroupPoints F G) * g) := rfl
    _ = ∑ i, ∑' c : t.RelativeCosets, β i * f i
        (((c.out : rationalImage F (fam.p J)) : AdelicGroupPoints F G) * g) :=
      Summable.tsum_finsetSum fun i _ => (hs i g).mul_left (β i)
    _ = _ := Finset.sum_congr rfl fun i _ => tsum_mul_left

end StandardParabolicFamily.NestedLeviParabolic

namespace AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {p : P ⟶ G}
  {K : Subgroup (AdelicGroupPoints F G)}

omit [IsAffineHom G.X.hom] in
/-- The parameter twist of a finite linear combination is the linear combination of the
twists. -/
theorem IsIwasawaCompact.parameterTwist_fintype_sum_mul (hK : IsIwasawaCompact p K)
    {κ : Type} [Fintype κ] (f : κ → AdelicGroupPoints F G → ℂ) (β : κ → ℂ)
    (lam : ComplexCharacterParameter F P) :
    hK.parameterTwist (fun y => ∑ i, β i * f i y) lam =
      fun g => ∑ i, β i * hK.parameterTwist (f i) lam g := by
  funext g
  simp only [IsIwasawaCompact.parameterTwist, Finset.sum_mul, mul_assoc]

end AdelicGroupPoints

namespace StandardParabolicFamily.StandardBruhatConstantTermData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {fam : StandardParabolicFamily F G}
  {K : Subgroup (AdelicGroupPoints F G)}
  {I Q : StandardIndex F G fam.i fam.ν} (b : fam.StandardBruhatConstantTermData I Q)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M Q
local notation "low" => fam.intrinsicStandardFamily Q
local notation "Param[" J "]" => ComplexCharacterParameter F (fam.P J)

attribute [local instance] isClosedImmersion_p closedU

local instance fullSourceContinuationIsAffineHomLevi : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

local notation "root[" sfam "," J "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (J).val, (sfam).f J⟩, (sfam).isCompatible J⟩ :
    ParabolicRootPresentation ((sfam).p J) ((sfam).l J) ((sfam).a J))

local instance fullSourceContinuationMonoSplit : Mono (low).i.hom.hom.left :=
  (low).maximalSplit.isSplitSubtorus.mono
local instance fullSourceContinuationFintypeWeylG : Fintype (relativeWeylGroup fam.i) :=
  @Fintype.ofFinite _ (fam.connectedReductive.finite_relativeWeylGroup _ fam.maximalSplit)
local instance fullSourceContinuationFintypeWeyl : Fintype (relativeWeylGroup (low).i) :=
  @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
local instance fullSourceContinuationMonoRootG :
    Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left := (root[fam,I]).mono_groupHom_f
local instance fullSourceContinuationMonoRoot (J : StandardIndex F M (low).i (low).ν) :
    Mono (CommGroupScheme.groupHom ((low).f J)).hom.hom.left := (root[low,J]).mono_groupHom_f

variable (w : b.FullSourceIndex)

local notation "J" => b.targetIndex w.val
local notation "L" => fam.intrinsicStandardIndex Q J (b.targetIndex_le w.val)
local notation "rG" => root[fam,I]
local notation "rL" => root[low,L]
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "hAG" => (fam.isCompatible I).splitComponent.1.isSplitSubtorus.1
local notation "hAL" => ((low).isCompatible L).splitComponent.1.isSplitSubtorus.1

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Regularity of a parameter for a smaller radius follows from regularity for a larger one. -/
private theorem isRegularParameter_of_le {P' M' : GroupScheme (Spec (CommRingCat.of F))}
    {A' : CommGroupScheme (Spec (CommRingCat.of F))} {p' : P' ⟶ G} {l' : M' ⟶ P'}
    {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation p' l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp) {R R' : ℝ}
    (hRR' : R ≤ R') {lam : ComplexCharacterParameter F P'}
    (h : r'.IsRegularParameter hA' hT' R' lam) : r'.IsRegularParameter hA' hT' R lam :=
  fun α hα => hRR'.trans_lt (h α hα)

set_option maxHeartbeats 4000000 in
/-- Assume finite expansions of intertwining operators on square-integrable induced forms and
the imaginary-axis continuation of relative Eisenstein series. Then the full-source Bruhat
summand of a square-integrable induced form has a continuation, meromorphic in coordinates,
pointwise in the adelic argument, with one domain of holomorphy containing the imaginary
axis; the continuation is the summand on a convergence chamber and is automorphic on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` at imaginary parameters. -/
theorem fullSourceBruhatSummandContinuation
    (hExp : IntertwiningSquareIntegrableExpansionStatement)
    (hRel : RelativeEisensteinImaginaryContinuationStatement)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hI : IsIwasawaCompact (fam.p I) K) (hMax : IsMaximalCompactSubgroup F G K)
    (hMaxL : ∀ L', IsMaximalCompactSubgroup F (fam.M L')
      (K.comap (map F (fam.M L') G (fam.l L' ≫ fam.p L')).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (φ : A → ℂ)
    (hφ : IsSquareIntegrableInducedForm K hI.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ)
    (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A I).toGrp) (hTr : IsSplitTorus r.data.T.toGrp) :
    ∃ (f : Param[I] → A → ℂ) (D : Set Param[I]),
      range (imaginaryParameter F (fam.P I)) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => f lam g) D) ∧
      (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hTr R lam → f lam = b.summand hKmin w.val φ lam) ∧
      ∀ x : RealCharacterParameter F (fam.P I),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
          (f (imaginaryParameter F (fam.P I) x)) := by
  classical
  have hKbot : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K := by
    have h : fam.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
      Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots])
    rw [← h]
    exact hKmin
  have hJ : IsIwasawaCompact (fam.p J) K :=
    fam.isIwasawaCompact_of_le (Q := ⟨∅, Set.empty_subset _⟩) (Set.empty_subset _) hKbot
  obtain ⟨cj, e, hw, he, him, hval⟩ := b.fullSourceBruhatIntertwiningModel w hKmin hI hJ
  have hee (lam : Param[I]) : e lam = b.transportedParameter w.val lam := by
    rw [← he]; rfl
  obtain ⟨n, ψ, co, D, hψ, hD, hco, R₀, hR₀⟩ := hExp F G (fam.P I) (fam.M I) (fam.U I)
    (fam.P J) (fam.M J) (fam.U J) (fam.A I) (fam.A J) (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r
    hA hTr (fam.p J) (fam.iU J) (fam.l J) (fam.a J) (root[fam,J]) (b.targetLeviRetraction w.val)
    (b.lift w.val).val cj fam.connectedReductive (fam.isUnipotentRadical I)
    (fam.isUnipotentRadical J) (fam.isIso_subgroupMultiplication_levi_radical J)
    (b.targetLeviRetraction_comp w.val) hw K hI hJ rho hsmooth
    (adelicDifferentialCommutator_of_smooth F G hsmooth) φ hMax hrho hφ
  choose E DE hE using fun i : Fin n =>
    hRel F G fam J Q (b.targetIndex_le w.val) (b.piece w.val).target K hJ hKmin hMax hMaxL rho
      hsmooth hrho (ψ i) (hψ i)
  choose RE hRE using fun i => (hE i).2.2.1
  obtain ⟨Rₗ, hRₗ⟩ := (Set.finite_range RE).bddAbove
  obtain ⟨Sₗ, hSₗ⟩ := b.transferRegularity w.val Rₗ
  obtain ⟨S₀, hS₀⟩ := rootPresentationRegularityComparison F G (fam.P I) (fam.M I) (fam.P I)
    (fam.M I) (fam.A I) (fam.A I) (fam.p I) (fam.l I) (fam.a I) (rG) (fam.p I) (fam.l I)
    (fam.a I) r hAG hT hA hTr fam.connectedReductive (𝟙 (fam.P I)) (Category.id_comp _) rfl rfl
    Sₗ
  have : FiniteDimensional ℂ Param[I] :=
    finiteDimensional_complexCharacterParameter r fam.connectedReductive
  let Dw : Set Param[I] := ⋂ i : Fin n, (D ∩ e ⁻¹' DE i)
  have hDw : IsOpenDenseInCoordinates Dw :=
    isOpenDenseInCoordinates_iInter_of_finite fun i =>
      (hco i).isOpenDenseInCoordinates.inter
        (((hE i).2.1 1).comp_linearEquiv e).isOpenDenseInCoordinates
  refine ⟨fun lam g => ∑ i, co i lam * E i (e lam) g, Dw, ?_, fun g => ?_, ⟨max R₀ S₀, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine mem_iInter.mpr fun i => ⟨hD ⟨x, rfl⟩, ?_⟩
    obtain ⟨y, hy⟩ := him x
    change e (imaginaryParameter F (fam.P I) x) ∈ DE i
    rw [← hy]
    exact (hE i).1 ⟨y, rfl⟩
  · have hterm (i : Fin n) : IsMeromorphicInCoordinatesOn
        (fun lam => co i lam * E i (e lam) g) Dw :=
      ((hco i).mul (((hE i).2.1 g).comp_linearEquiv e)).congr_mono hDw
        (iInter_subset (fun i : Fin n => D ∩ e ⁻¹' DE i) i) fun _ _ => rfl
    have hsum := IsMeromorphicInCoordinatesOn.sum Finset.univ hDw fun i _ => hterm i
    convert hsum using 1
    funext lam
    simp only [Finset.sum_apply]
  · intro lam hlam
    have hlam₀ : r.IsRegularParameter hA hTr R₀ lam :=
      isRegularParameter_of_le r hA hTr (le_max_left _ _) hlam
    have hlamG : (rG).IsRegularParameter hAG hT Sₗ lam := by
      refine hS₀ lam ?_
      rw [parameterRestrict_id]
      exact isRegularParameter_of_le r hA hTr (le_max_right _ _) hlam
    have hlamL := hSₗ lam hlamG
    have hreg (i : Fin n) := (hRE i) (e lam) (by
      refine isRegularParameter_of_le (rL) hAL hT (hRₗ ⟨i, rfl⟩) ?_
      rw [hee]
      exact hlamL)
    funext g
    rw [summand_eq_relativeEisensteinSeries, hval φ hφ.1.1 lam,
      show hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J) cj
          (b.targetLeviRetraction w.val) (b.lift w.val).val φ lam =
        fun y => ∑ i, co i lam * ψ i y from funext (hR₀ lam hlam₀),
      hJ.parameterTwist_fintype_sum_mul,
      (b.piece w.val).target.relativeEisensteinSeries_fintype_sum_mul _ _
        fun i => (hreg i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [(hreg i).2]
  · intro x
    obtain ⟨y, hy⟩ := him x
    have hfun : (fun g => ∑ i, co i (imaginaryParameter F (fam.P I) x) *
          E i (e (imaginaryParameter F (fam.P I) x)) g) =
        ∑ i, co i (imaginaryParameter F (fam.P I) x) •
          E i (e (imaginaryParameter F (fam.P I) x)) := by
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← fam.mem_automorphicSubmodule]
    change (fun g => ∑ i, co i (imaginaryParameter F (fam.P I) x) *
      E i (e (imaginaryParameter F (fam.P I) x)) g) ∈
        fam.automorphicSubmodule hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q
    rw [hfun]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← hy, fam.mem_automorphicSubmodule]
    exact (hE i).2.2.2 y

end StandardParabolicFamily.StandardBruhatConstantTermData

set_option maxHeartbeats 1000000 in
/-- The finite expansion of intertwining operators on square-integrable induced forms and the
imaginary-axis continuation of relative Eisenstein series imply the continuation of the
full-source Bruhat summands: the continuations of the individual summands are combined over the
finitely many full-source indices, on the intersection of their domains and above the largest
of their radii. -/
theorem fullSourceBruhatContinuationReduction : FullSourceBruhatContinuationReductionStatement := by
  intro hExp hRel F _ _ G _ _ _ fam I J b K hKI hKmin hKmax hKM N d rho hsmooth hrho φ hφ _ r _ _ _
    hA hT
  classical
  choose term D hD hmero hRex hauto using fun w : b.FullSourceIndex =>
    b.fullSourceBruhatSummandContinuation w hExp hRel hKmin hKI hKmax hKM rho hsmooth hrho φ hφ r
      hA hT
  choose R hR using hRex
  have : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P I)) :=
    finiteDimensional_complexCharacterParameter r fam.connectedReductive
  obtain ⟨R', hR'⟩ := (Set.finite_range R).bddAbove
  refine ⟨term, ⋂ w, D w, subset_iInter fun w => hD w, fun w g => ?_, ⟨R', ?_⟩, fun x w => hauto w x⟩
  · exact (hmero w g).congr_mono
      (isOpenDenseInCoordinates_iInter_of_finite fun w => (hmero w 1).isOpenDenseInCoordinates)
      (iInter_subset D w) fun _ _ => rfl
  · intro lam hlam w
    exact hR w lam fun α hα => (hR' ⟨w, rfl⟩).trans_lt (hlam α hα)

end Langlands.Global
