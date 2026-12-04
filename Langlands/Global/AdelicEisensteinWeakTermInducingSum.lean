import Langlands.Global.AdelicContinuedEqualLeviBruhat
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicSquareIntegrableTwistUniqueness
import Langlands.Global.AdelicWeakShellSquareIntegrableSlice

/-! # Finite inducing sums and proper-target terms of the weak Bruhat expansion -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] isClosedImmersion_p closedU

private local instance inducingSumLeviAffine (Q : StandardIndex F G fam.i fam.ν) : IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance inducingSumLeviFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Param[" P "]" => ComplexCharacterParameter F (fam.P P)
local notation "hMin" => fam.isIwasawaCompact_index hK (fam.indexOfSimpleRoots ∅)
local notation "hQ[" Q "]" => fam.isIwasawaCompact_index hK Q

section BruhatSum

/-- The continued full-source terms with full target intersection give a finite
sum of parameter twists of square-integrable inducing forms of the target. The
remaining sum has strictly smaller target intersections. -/
def WeakBruhatInducingSumStatement
    {source target : Idx} (b : fam.StandardBruhatConstantTermData source target)
  (hKP : IsIwasawaCompact (fam.p source) K)
  (r : ParabolicRootPresentation (fam.p source) (fam.l source) (fam.a source))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A source).toGrp) (hT : IsSplitTorus r.data.T.toGrp) : Prop :=
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ φ : A → ℂ, IsSquareIntegrableInducedForm K hKP.isCompact rho hsmooth hcalc
    (fam.p source) (fam.iU source) (fam.l source) φ →
  ∀ (term : b.FullSourceIndex → Param[source] → A → ℂ) (D : Set Param[source]),
    range (imaginaryParameter F (fam.P source)) ⊆ D →
    (∀ w g, IsMeromorphicInCoordinatesOn (fun lam => term w lam g) D) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ w : b.FullSourceIndex, term w lam = b.summand hMin w.val φ lam) →
  ∀ lam ∈ range (imaginaryParameter F (fam.P source)),
    ∃ (k : ℕ) (u : Fin k → A → ℂ) (mu : Fin k → Param[target]),
      (∀ i, IsSquareIntegrableInducedForm K hQ[target].isCompact rho hsmooth hcalc
        (fam.p target) (fam.iU target) (fam.l target) (u i)) ∧
      (∑ w : b.FullSourceIndex, term w lam) =
        (∑ i, hQ[target].parameterTwist (u i) (mu i)) +
          ∑ w ∈ Finset.univ.filter (fun w : b.FullSourceIndex => b.targetIndex w.val ≠ target), term w lam

set_option maxHeartbeats 3200000 in
theorem weakBruhatInducingSum
    {source target : Idx} (b : fam.StandardBruhatConstantTermData source target)
  (hKP : IsIwasawaCompact (fam.p source) K)
  (r : ParabolicRootPresentation (fam.p source) (fam.l source) (fam.a source))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A source).toGrp) (hT : IsSplitTorus r.data.T.toGrp) :
    fam.WeakBruhatInducingSumStatement (source := source) (target := target) hK rho hsmooth hcalc b hKP r hA hT := by
  classical
  intro hMax hrho φ hφ term D hD hTerm ⟨Rt, hRt⟩ lam hlam
  choose c π k v a U _ _ hv _ _ _ hEq using fun w : b.EqualLeviIndex =>
    b.continuedEqualLeviBruhatSummand hMin hKP hQ[target] r hA hT rho hsmooth hcalc φ
      intertwiningSquareIntegrableExpansion hMax hrho hφ w (term w.val) D hD (hTerm w.val)
      ⟨Rt, fun z hz => hRt z hz w.val⟩
  let L := Σ w : b.EqualLeviIndex, Fin (k w)
  let e := Fintype.equivFin L
  let u (j : L) := a j.1 j.2 lam • v j.1 j.2
  let mu (j : L) := weylParameter (fam.l source) (c j.1) (π j.1) lam
  refine ⟨Fintype.card L, u ∘ e.symm, mu ∘ e.symm, ?_, ?_⟩
  · intro j
    exact (squareIntegrableInducedForms (fam.p target) (fam.l target) hQ[target].isCompact rho hsmooth hcalc
      (fam.iU target)).smul_mem _ (hv (e.symm j).1 (e.symm j).2)
  have he : (∑ i : Fin (Fintype.card L), hQ[target].parameterTwist ((u ∘ e.symm) i) ((mu ∘ e.symm) i)) =
      ∑ w : b.EqualLeviIndex, term w.val lam := by
    rw [← Fintype.sum_equiv e (fun j => hQ[target].parameterTwist (u j) (mu j)) _
      (fun j => by simp only [Function.comp_apply, Equiv.symm_apply_apply]), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hEq w lam hlam]
    simp only [u, mu, IsIwasawaCompact.parameterTwist_smul]
  rw [he]
  rw [← Finset.sum_subtype (p := fun w : b.FullSourceIndex => b.targetIndex w.val = target)
    (Finset.univ.filter (fun w : b.FullSourceIndex => b.targetIndex w.val = target)) (by simp)
    (fun w => term w lam)]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : b.targetIndex w.val = target
  · simp [hw]
  · simp [hw]

end BruhatSum

/-- At the minimal parabolic every full-source weak Bruhat term has full target
intersection. In any square-integrable finite-twist decomposition of the weak term,
the displayed twists therefore sum to the entire weak term. -/
def MinimalWeakTermTwistSumStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → IsMaximalCompactSubgroup F G K →
  (∀ J : Idx, IsMaximalCompactSubgroup F (fam.M J)
    (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) → IsClosedSubgroup rho →
  ∀ (P : Idx) (φ : A → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
  ∀ (hKP : IsIwasawaCompact (fam.p P) K)
    (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (E : Param[P] → A → ℂ) (DE : Set Param[P]),
    range (imaginaryParameter F (fam.P P)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKP.eisensteinSeries φ lam) →
  ∀ (x : RealCharacterParameter F (fam.P P)) (χ : A → ℂ)
    (s : Finset (Param[fam.bot])) (v : Param[fam.bot] → A → ℂ),
    fam.IsWeakConstantTerm hsmooth Kinf rho fam.bot (E (imaginaryParameter F (fam.P P) x)) χ →
    fam.IsSquareIntegrableTwistDecomposition rho hsmooth hcalc hQ[fam.bot] χ s v →
    χ = ∑ lam ∈ s, hQ[fam.bot].parameterTwist (v lam) lam

set_option maxHeartbeats 3300000 in
theorem minimalWeakTermTwistSum : fam.MinimalWeakTermTwistSumStatement hK rho hsmooth hcalc := by
  classical
  intro hWB hMax hMaxM hrho P φ hφ hKP r _ _ _ hA hT E DE hDE hE hReg x χ s v hχ hDec
  obtain ⟨b⟩ := fam.nonempty_standardBruhatConstantTermData P fam.bot
  obtain ⟨term, D, hD, hTerm, hTermReg, hWeak⟩ := hWB F G fam P fam.bot b K hKP hMin hMax hMaxM
    rho hsmooth hrho φ hφ r hA hT E DE hDE hE hReg
  let lam := imaginaryParameter F (fam.P P) x
  obtain ⟨k, u, mu, hu, hsum⟩ := fam.weakBruhatInducingSum hK rho hsmooth hcalc b hKP r hA hT
    hMax hrho φ hφ term D hD hTerm hTermReg lam (mem_range_self x)
  have hEmpty : Finset.univ.filter (fun w : b.FullSourceIndex => b.targetIndex w.val ≠ fam.bot) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro w _ hw
    exact hw (le_antisymm (b.targetIndex_le w.val) (Set.empty_subset _))
  rw [hEmpty, Finset.sum_empty, add_zero] at hsum
  have hExact : χ = ∑ i, hQ[fam.bot].parameterTwist (u i) (mu i) := (hχ.unique (hWeak x).2).trans hsum
  have hOrth : fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc fam.bot
      (χ - ∑ i, hQ[fam.bot].parameterTwist (u i) (mu i)) := by
    rw [← hExact, sub_self]
    exact (fam.squareIntegrableOrthogonalSubmodule fam.bot hK.isCompact rho hsmooth hcalc).zero_mem
  exact hExact.trans (IsSquareIntegrableTwistDecomposition.twistSum_eq fam rho hsmooth hcalc
    hQ[fam.bot] hDec Finset.univ mu u (fun i _ => hu i) hOrth).symm

end Langlands.Global.StandardParabolicFamily
