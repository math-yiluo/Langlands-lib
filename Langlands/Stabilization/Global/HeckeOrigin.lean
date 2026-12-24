import Langlands.Stabilization.Global.HeckeCoverage
import Langlands.Stabilization.Global.HeckeTraceClass
import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Spectral.AdelicLabelTransfer
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Joint Hecke traces from a discrete model with zero fixed height -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral
universe v w

namespace HeckeOrigin

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : AdelicTwist F G} (M : AdelicDiscreteModel T)

/-- Inversion on the split centre kills the invariant logarithmic projection. -/
theorem height_zero (h : ∀ z ∈ canonicalSubgroup F G, M.B.θ z = z⁻¹) :
    Subsingleton M.A := by
  have hz (x : M.A) : x = 0 := by
    obtain ⟨z, he⟩ := (positiveCentreLogEquiv F G M.induction.hG).surjective
      (Multiplicative.ofAdd (M.B.embed x))
    rw [positiveCentreLogEquiv_apply] at he
    have e : characterLog F G z.val = M.B.embed x := congrArg Multiplicative.toAdd he
    have t := M.B.log_θ z.val
    rw [h _ z.property, show characterLog F G z.val⁻¹ = -characterLog F G z.val from
      congrArg Multiplicative.toAdd (map_inv (characterLogHom F G) z.val), e] at t
    have p := M.B.project_θ (M.B.embed x)
    rw [← t, map_neg, M.B.project_embed] at p
    have q : (2 : ℝ) • x = 0 := by
      rw [two_smul ℝ]
      exact neg_eq_iff_add_eq_zero.mp p
    exact (smul_eq_zero.mp q).resolve_left (by norm_num)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Selection at a pair overwrites the initialization of the proper terms. -/
theorem selected_reference (s r : Label F G M.induction.hsmooth)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (FinitePlace F)) :
    selected s L V M.B (M.family.terms M.inputs r L V) =
      M.family.terms M.inputs s L V := rfl

/-- With the Euclidean measure the integral over a trivial frequency space
has mass one. -/
theorem integral_at_zero [Subsingleton M.A] (f : M.A → ℂ) : (∫ x, f x) = f 0 := by
  let b := stdOrthonormalBasis ℝ M.A
  have h : (volume : Measure M.A) Set.univ = 1 := by
    have hp : (parallelepiped b).Nonempty :=
      Set.Nonempty.image _ (Set.nonempty_Icc.mpr zero_le_one)
    rw [← Subsingleton.eq_univ_of_nonempty hp, b.volume_parallelepiped]
  have hf : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
  calc
    _ = ∫ _ : M.A, f 0 := congrArg (fun u : M.A → ℂ => ∫ x, u x) hf
    _ = f 0 := by simp [integral_const, Measure.real, h]

private def transport {m n : ℕ} {s : SmoothOfRelativeDimension m G.X.hom}
    {t : SmoothOfRelativeDimension n G.X.hom} (e : m = n) (j : Label F G s) : Label F G t := by
  subst n
  exact j

private theorem coefficient_transport [Subsingleton M.A]
    {n : ℕ} {s : SmoothOfRelativeDimension n G.X.hom} (e : n = M.induction.d)
    (j : Label F G s) (r : Label F G M.induction.hsmooth)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (FinitePlace F)) {f : AdelicGroupPoints F G → ℂ}
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))) :
    coefficient j L V M.B (M.family.terms M.inputs r L V) hf 0 =
      let a : Label F G M.induction.hsmooth := transport e j
      let P := M.family.terms M.inputs a L V
      Operators.trace a L V M.B P (piDisc a L V M.B P hf 0) := by
  subst n
  rw [coefficient_zero, integral_at_zero M]
  change _ = Operators.trace j L V M.B (M.family.terms M.inputs j L V)
    (piDisc j L V M.B (M.family.terms M.inputs j L V) hf 0)
  rw [trace_piDisc, trace_piDisc, selected_reference, ProperFamily.selected_terms]

/-- Comparison for an arbitrary pair of characters, including pairs omitted
from the display. -/
theorem coefficient_value [Subsingleton M.A] (r : Label F G M.induction.hsmooth)
    (K : AdelicLevels F G) (V : Finset (FinitePlace F))
    (ν : CanonicalInfinitesimalCharacter F G T.smooth) (c : K.Character V)
    (φ : T.Test) {f : AdelicGroupPoints F G → ℂ}
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hφ : φ.val = f) :
    coefficient (heckeLabel T.smooth V (K.away V) (ν, c)) K.L V M.B
      (M.family.terms M.inputs r K.L V) hf 0 = M.value K V ν c φ 0 := by
  subst f
  exact coefficient_transport M M.dimension.symm _ r K.L V hf

section Chart

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {D : AdelicTwist F X.G} {K : AdelicLevels F X.G}
  {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
  (C : X.TestChart D K) (R : AdelicDiscreteModel D) (r : Label F X.G R.induction.hsmooth)

/-- Use the same induction data, origin, twisting operator and proper family. -/
abbrev levi : HeckeLevi X R.A R.κ where
  inductionData := R.induction
  B := R.B
  central := C.central
  theta := MulEquiv.ext fun x => (R.theta x).trans (C.theta x).symm
  family := R.family
  inputs := R.inputs
  reference := r
  test f := (X.D.toCompactTest C.central f).integrable

variable (S : AdelicSpectrum.{v,w} D K ram SpecIndex) (d : SpecIndex → ℂ)

/-- The level may display additional zero pairs. Every nonzero part must
occur, with a compatible family realizing its actual outside character. -/
structure Display (V : Finset (FinitePlace F)) where
  good : X.V ⊆ V
  contains : ram ⊆ V
  pairs : Set (CanonicalInfinitesimalCharacter F X.G D.smooth × K.Character V)
  complete : ∀ ν c, S.part d V ν c ≠ 0 → (ν, c) ∈ pairs
  family : pairs → X.U.CAAt X.D V
  satake : ∀ a : pairs, AdelicLevels.Realizes a.val.2 (family a).val

variable {S d} (N : AdelicSpectralNorms D) {V : Finset (FinitePlace F)}
  (U : Display (X := X) S d V)

def joint : HeckeJoint X V where
  good := U.good
  twist := D
  theta := C.theta
  compact := C.compact
  norms := N
  K := K.away V
  level := (K.away_eq V).trans (by rw [C.level])
  pairs := U.pairs
  family := U.family
  satake a := (U.satake a).single

/-- Fixed-radius hypotheses on the actual selected operators of the model. -/
def AtLevels (S : AdelicSpectrum.{v,w} D K ram SpecIndex) (d : SpecIndex → ℂ)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) : Prop :=
  ∃ᶠ V : Finset (FinitePlace F) in atTop, ∃ U : Display (X := X) S d V,
    ∀ t, 0 ≤ t → (levi C R r).AtRadius (joint C N U) t (I t)

end Chart

end HeckeOrigin

open HeckeOrigin

/-- Compare the selected height coefficient and the unshifted virtual trace
on each pair, then obtain the cofinal ambient comparison. -/
def HeckeOriginStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {D : AdelicTwist F X.G} {K : AdelicLevels F X.G}
    {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
    (C : X.TestChart D K) (M : AdelicDiscreteModel D) (r : Label F X.G M.induction.hsmooth)
    (S : AdelicSpectrum.{v,w} D K ram SpecIndex) (N : AdelicSpectralNorms D) (d : SpecIndex → ℂ),
    (∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) → M.Realizes K S N d →
    Subsingleton M.A ∧
    (∀ V (U : Display (X := X) S d V) (f : X.Level V) (φ : D.Test), φ.val = f.val →
      (∀ a : U.pairs, (levi C M r).joint (joint C N U) f a =
        M.value K V a.val.1 a.val.2 φ 0) ∧
      (IsUnitOff K.L V φ.val →
        Nonempty ((levi C M r).PairTrace (joint C N U) S d f φ))) ∧
    ∀ I : ℝ → X.D.space →ₗ[ℂ] ℂ, AtLevels C M r N S d I →
      (levi C M r).Cofinal S N d I

end Langlands.Stabilization.Global
