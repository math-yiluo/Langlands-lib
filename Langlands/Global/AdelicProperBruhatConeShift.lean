import Langlands.Global.AdelicBruhatConeExponents
import Langlands.Global.AdelicRelativeSeriesTranslation
import Langlands.Global.AdelicSiegelConeAffineShift

/-! # Cone shift equations for the complementary Bruhat sum -/

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints AdelicSiegelFactors Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic Langlands.Group.RelativeWeylIndexing
  Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)

local notation "Param[" S "]" => ComplexCharacterParameter F (fam.P S)
local notation "Fun" => AdelicGroupPoints F G → ℂ
local notation "Root" => SimpleRoot fam.i fam.ν
local notation "Δc" => ComplementarySimpleRoot fam J

/-- Bruhat cells whose source intersection is a proper subparabolic. -/
abbrev ProperSourceIndex : Type := {w : b.Index // b.sourceIndex w ≠ I}

instance : Fintype b.ProperSourceIndex := Fintype.ofFinite _

/-- The raw exponent on the target intersection for a normalized source exponent
and the inducing parameter. -/
def cellRawExponent (w : b.Index) (mu : Param[b.sourceIndex w]) (lam : Param[I]) :
    Param[b.targetIndex w] :=
  b.transportedParameter w lam +
    weylParameter (fam.l (b.sourceIndex w)) (b.piece w).conjugation
      (b.targetLeviRetraction w) mu + halfModulusParameter F (fam.P (b.targetIndex w))

/-- The normalized inner exponent restricts to the sum of the two Weyl labels. The
half-modulus factor at the lifted positive point is the outer half-modulus factor. -/
theorem parameterPower_nestedSplit_cellRawExponent (w : b.Index)
    (mu : Param[b.sourceIndex w]) (lam : Param[I]) (a : fam.positiveSplitComponent J) :
    parameterPower F (fam.P J) (fam.nestedSplitParameter (b.targetIndex_le w) (b.cellRawExponent w mu lam))
      a.val = parameterPower F (fam.P J)
      (b.targetWeylParameter w lam + b.targetSplitWeylParameter w mu + halfModulusParameter F (fam.P J))
      a.val := by
  have hmod := standardNestedHalfModulusCompatibility F G fam (b.targetIndex w) J
    (b.targetIndex_le w) a (fam.splitLift (b.targetIndex_le w) a) (fam.map_splitLift (b.targetIndex_le w) a)
  change parameterPower F (fam.P (b.targetIndex w)) (halfModulusParameter F (fam.P (b.targetIndex w)))
    (fam.splitLift (b.targetIndex_le w) a).val = parameterPower F (fam.P J)
      (halfModulusParameter F (fam.P J)) a.val at hmod
  simp only [cellRawExponent, map_add, parameterPower_add]
  rw [fam.parameterPower_nestedSplitParameter (b.targetIndex_le w) (halfModulusParameter F _), hmod]
  rfl

section Cell

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)

set_option maxHeartbeats 1500000 in
/-- The polynomial orbit expansion of a cell integral gives the outer translation
equation for that actual relative Bruhat summand. -/
theorem isTranslationPolynomialSolution_summand_of_innerOrbits
    {k : ℕ} (w : b.Index) (φ : Fun) (lam : Param[I])
    (mu : Fin k → Param[b.sourceIndex w]) (d : ℕ) (c : Fin k → Fun)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p (b.targetIndex w))
      (fam.iU (b.targetIndex w)) (fam.l (b.targetIndex w))) (b.intertwiningValue hKmin w φ lam))
    (hsum : (b.piece w).target.HasSummableRelativeSeries (b.intertwiningValue hKmin w φ lam))
    (heq : b.intertwiningValue hKmin w φ lam = ∑ i, c i)
    (horbit : ∀ i, fam.HasPolynomialOrbit (b.targetIndex w) (b.cellRawExponent w (mu i) lam) d (c i))
    (a : fam.positiveSplitComponent J) :
    IsTranslationPolynomialSolution (map F (fam.P J) G (fam.p J) a.val)
      (∏ i, (X - C (parameterPower F (fam.P J)
        (b.targetWeylParameter w lam + b.targetSplitWeylParameter w (mu i) +
          halfModulusParameter F (fam.P J)) a.val)) ^ (d + 1)) (b.summand hKmin w φ lam) := by
  have hw := (b.piece w).target.relativeSeriesTranslation (b.targetIndex_le w)
    (fun i => b.cellRawExponent w (mu i) lam) (fun _ => d) c (b.intertwiningValue hKmin w φ lam)
    hinv hsum heq horbit a
  change IsTranslationPolynomialSolution (map F (fam.P J) G (fam.p J) a.val)
    (∏ i, (X - C (parameterPower F (fam.P J) (fam.nestedSplitParameter (b.targetIndex_le w)
      (b.cellRawExponent w (mu i) lam)) a.val)) ^ (d + 1)) (b.summand hKmin w φ lam) at hw
  simp only [b.parameterPower_nestedSplit_cellRawExponent] at hw
  exact hw

end Cell

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)

set_option maxHeartbeats 1500000 in
open scoped Classical in
/-- The continued complementary sum has cone shift equations if its regular cell integrals
have the supplied raw exponent expansions with strictly negative normalized source labels. -/
def ProperBruhatConeShiftStatement [Fintype Root] [Fintype Δc] : Prop :=
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
  ∀ (δ : ℝ), 0 < δ →
  ∀ (φ : Fun) (rem : Param[I] → Fun) (D : Set Param[I]),
    Set.range (imaginaryParameter F (fam.P I)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => rem lam g) D) →
  ∀ (k : b.ProperSourceIndex → ℕ) (d : ℕ)
    (mu : ∀ w : b.ProperSourceIndex, Fin (k w) → Param[b.sourceIndex w.val]),
    (∀ (w : b.ProperSourceIndex) (i : Fin (k w)),
      fam.HasNegativeRelativeExponentCoefficients I (b.sourceIndex w.val) (mu w i)) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      rem lam = ∑ w : b.ProperSourceIndex, b.summand hKmin w.val φ lam ∧
      ∀ w : b.ProperSourceIndex,
        let f := b.intertwiningValue hKmin w.val φ lam
        let L := b.targetIndex w.val
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) f ∧
        (b.piece w.val).target.HasSummableRelativeSeries f ∧
        ∃ c : Fin (k w) → Fun, f = ∑ i, c i ∧
          ∀ i, fam.HasPolynomialOrbit L (b.cellRawExponent w.val (mu w i) lam) d (c i)) →
    ∃ ε > 0, ∃ m : ℕ, ∀ x : RealCharacterParameter F (fam.P I),
      HasConeShiftEquations F G fam.T fam.i fam.ν T₀ j J.val δ ε m
        (rem (imaginaryParameter F (fam.P I) x))

set_option maxHeartbeats 2500000 in
/-- Apply relative translation on each actual cell and continue the product equation
of their sum. The affine labels have finite strict real patterns on the imaginary axis. -/
theorem properBruhatConeShift [Fintype Root] [Fintype Δc] :
    b.ProperBruhatConeShiftStatement hKmin r hA hT j := by
  classical
  intro hsetup δ hδ φ rem D hD hrem k d mu hneg hreg
  let Label := Σ w : b.ProperSourceIndex, Fin (k w)
  let n := Fintype.card Label
  let e : Label ≃ Fin n := Fintype.equivFin Label
  let slope (i : Fin n) := b.targetWeylParameter (e.symm i).1.val
  let cellOffset (q : Label) := b.targetSplitWeylParameter q.1.val (mu q.1 q.2)
  let offset (i : Fin n) := cellOffset (e.symm i)
  have hoff (q : Label) : offset (e q) = cellOffset q :=
    congrArg cellOffset (e.symm_apply_apply q)
  have hlab (i : Fin n) :=
    b.exists_cone_coefficients_targetSplitWeylParameter (e.symm i).1.val (e.symm i).1.property
      (mu (e.symm i).1 (e.symm i).2) (hneg (e.symm i).1 (e.symm i).2) j
  choose coeff hnonpos hstrict hpair using hlab
  have hann : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ a : fam.positiveSplitComponent J,
        IsTranslationPolynomialSolution (map F (fam.P J) G (fam.p J) a.val)
          (∏ i, (X - C (parameterPower F (fam.P J)
            (slope i lam + offset i + halfModulusParameter F (fam.P J)) a.val)) ^ (d + 1)) (rem lam) := by
    obtain ⟨R, hR⟩ := hreg
    refine ⟨R, fun lam hlam a => ?_⟩
    obtain ⟨heq, hc⟩ := hR lam hlam
    rw [heq, ← e.prod_comp, Fintype.prod_sigma]
    apply isTranslationPolynomialSolution_sum_prod Finset.univ
    intro w _
    obtain ⟨hinv, hsum, c, hceq, hcOrbit⟩ := hc w
    simp only [slope, Equiv.symm_apply_apply, hoff, cellOffset]
    exact b.isTranslationPolynomialSolution_summand_of_innerOrbits hKmin w.val φ lam
      (mu w) d c hinv hsum hceq hcOrbit a
  obtain ⟨ε, hε, hshift⟩ := fam.siegelConeAffineShift j J r hA hT hsetup δ hδ rem D hD hrem
    n d slope offset coeff (fun i => ⟨hnonpos i, hstrict i⟩) hpair hann
  exact ⟨ε, hε, n * (d + 1), hshift⟩

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
