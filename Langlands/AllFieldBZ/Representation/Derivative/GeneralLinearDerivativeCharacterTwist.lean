import Langlands.AllFieldBZ.Representation.Derivative.Iteration
import Langlands.AllFieldBZ.Group.GL.Padic
import Langlands.Representation.Derivative.GeneralLinearDerivativeDeterminantTwistProof

/-!
# General-linear derivatives commute with determinant character twists

Over an arbitrary nonarchimedean local field, the Bernstein–Zelevinsky derivative
`GL_N → GL_(N-k)` carries the twist by `η ∘ det` on `GL_N` to the twist by `η ∘ det` on
`GL_(N-k)`, for every smooth character `η` of `Fˣ`, up to a natural isomorphism. The proof is
the proof of `Langlands.Derivative.generalLinearDerivativeDeterminantTwist` with the character
`|det|^s` replaced by `η ∘ det`; its field-independent steps are reused. See the paired Markdown.
-/

noncomputable section

open CategoryTheory

namespace Langlands.AllFieldBZ.Derivative.CharacterTwist

open Langlands.GeneralLinear Langlands.GeneralLinear.Mirabolic Langlands.HarmonicAnalysis
open Langlands.Derivative.DeterminantTwist (pasteIso twistCommIso pullbackTwistIso
  localizationPullbackTwistIso)

universe uF uV

variable {F : LocalFieldPackage.{uF}}

/-! ## The determinant characters -/

/-- The character `η ∘ det` of `GL_m`. -/
abbrev determinantCharacter (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (m : ℕ) :
    GeneralLinear m F.Carrier →* ℂˣ := by
  letI := T.topology
  exact η.toMonoidHom.comp determinant

theorem isOpen_ker_determinantCharacter (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (m : ℕ) :
    letI := T.topology
    IsOpen ((determinantCharacter T η m).ker : Set (GeneralLinear m F.Carrier)) := by
  let := T.topology
  exact η.isOpen_ker.preimage (T.generalLinearDeterminant m).continuous

/-- The character `η ∘ det` of `GL_(n+1)`, restricted to the mirabolic subgroup. -/
abbrev mirabolicCharacter (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    mirabolic n F.Carrier →* ℂˣ := by
  letI := T.topology
  exact (determinantCharacter T η (n + 1)).comp (mirabolic n F.Carrier).subtype

theorem isOpen_ker_mirabolicCharacter (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    IsOpen ((mirabolicCharacter T η n).ker : Set (mirabolic n F.Carrier)) := by
  let := T.topology
  exact (isOpen_ker_determinantCharacter T η (n + 1)).preimage continuous_subtype_val

/-- Every element of the mirabolic radical has determinant one. -/
theorem determinant_radical {K : Type*} [Field K] {n : ℕ} (u : radical n K) :
    GeneralLinear.determinant ((u : mirabolic n K) : GeneralLinear (n + 1) K) = 1 := by
  have hu : ((u : mirabolic n K) : GeneralLinear (n + 1) K) ∈
      GeneralLinear.upperUnipotent (n + 1) K :=
    radical_le_upperUnipotent u.property
  apply Units.ext
  change Matrix.det (u : mirabolic n K).val.val = 1
  rw [Matrix.det_of_isUpperTriangular hu.1]
  exact Finset.prod_eq_one fun i _ => hu.2 i

theorem radical_le_ker_mirabolicCharacter (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    radical n F.Carrier ≤ (mirabolicCharacter T η n).ker := by
  let := T.topology
  intro u hu
  change η.toMonoidHom (determinant (u : GeneralLinear (n + 1) F.Carrier)) = 1
  rw [determinant_radical (⟨u, hu⟩ : radical n F.Carrier), map_one]

/-- Through the Levi equivalence, the mirabolic character is `η ∘ det` on `GL_n`. -/
theorem mirabolicCharacter_levi (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    ((mirabolicCharacter T η n).comp (leviSubgroup n F.Carrier).subtype).comp
        (leviContinuousEquiv (n := n) (F := F.Carrier)).toMonoidHom =
      determinantCharacter T η n := by
  let := T.topology
  apply MonoidHom.ext
  intro g
  change η.toMonoidHom (determinant (levi g).val) = η.toMonoidHom (determinant g)
  rw [Langlands.Derivative.JacquetNormalization.determinant_levi]

/-- Through the successor equivalence, the rank `n + 1` mirabolic character is the rank `n`
mirabolic character. -/
theorem mirabolicCharacter_successor (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    ((mirabolicCharacter T η (n + 1)).comp (successorSubgroup n F.Carrier).subtype).comp
        (successorContinuousEquiv (n := n) (F := F.Carrier)).toMonoidHom =
      mirabolicCharacter T η n := by
  let := T.topology
  apply MonoidHom.ext
  intro h
  change η.toMonoidHom (determinant (successor h).val) = η.toMonoidHom (determinant h.val)
  rw [Langlands.Derivative.JacquetNormalization.determinant_successor]

/-! ## The minus functors -/

/-- Unnormalized `Ψ⁻` carries `η ∘ det` on `P_(n+1)` to `η ∘ det` on `GL_n`. -/
def psiMinusUnnormalizedTwistIso (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    SmoothRep.twistFunctor (mirabolicCharacter T η n)
        (isOpen_ker_mirabolicCharacter T η n) ⋙
        Mirabolic.psiMinusUnnormalized.{uV, uF} T n ≅
      Mirabolic.psiMinusUnnormalized T n ⋙
        SmoothRep.twistFunctor (determinantCharacter T η n)
          (isOpen_ker_determinantCharacter T η n) := by
  letI := T.topology
  exact localizationPullbackTwistIso (radical n F.Carrier) 1 (leviSubgroup n F.Carrier)
    leviSubgroup_le_normalizer
    (Jacquet.Localization.isInvariant_one _ _ leviSubgroup_le_normalizer)
    (leviContinuousEquiv (n := n) (F := F.Carrier)).toMonoidHom
    (leviContinuousEquiv (n := n) (F := F.Carrier)).continuous
    (mirabolicCharacter T η n) (isOpen_ker_mirabolicCharacter T η n)
    (radical_le_ker_mirabolicCharacter T η n)
    (determinantCharacter T η n) (isOpen_ker_determinantCharacter T η n)
    (mirabolicCharacter_levi T η n)

/-- Unnormalized `Φ⁻` carries `η ∘ det` on `P_(n+2)` to `η ∘ det` on `P_(n+1)`. -/
def phiMinusUnnormalizedTwistIso (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    SmoothRep.twistFunctor (mirabolicCharacter T η (n + 1))
        (isOpen_ker_mirabolicCharacter T η (n + 1)) ⋙
        Mirabolic.phiMinusUnnormalized.{uV, uF} T ψ n ≅
      Mirabolic.phiMinusUnnormalized T ψ n ⋙
        SmoothRep.twistFunctor (mirabolicCharacter T η n)
          (isOpen_ker_mirabolicCharacter T η n) := by
  letI := T.topology
  exact localizationPullbackTwistIso (radical (n + 1) F.Carrier) (T.mirabolicTheta ψ n)
    (successorSubgroup n F.Carrier) successorSubgroup_le_normalizer
    (Langlands.Derivative.Mirabolic.theta_isInvariant ψ n)
    (successorContinuousEquiv (n := n) (F := F.Carrier)).toMonoidHom
    (successorContinuousEquiv (n := n) (F := F.Carrier)).continuous
    (mirabolicCharacter T η (n + 1)) (isOpen_ker_mirabolicCharacter T η (n + 1))
    (radical_le_ker_mirabolicCharacter T η (n + 1))
    (mirabolicCharacter T η n) (isOpen_ker_mirabolicCharacter T η n)
    (mirabolicCharacter_successor T η n)

/-- Normalized `Ψ⁻` commutes with `η ∘ det`; its normalization twist commutes with it. -/
def psiMinusTwistIso (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    SmoothRep.twistFunctor (mirabolicCharacter T η n)
        (isOpen_ker_mirabolicCharacter T η n) ⋙ Mirabolic.psiMinus.{uV, uF} T n ≅
      Mirabolic.psiMinus T n ⋙
        SmoothRep.twistFunctor (determinantCharacter T η n)
          (isOpen_ker_determinantCharacter T η n) := by
  letI := T.topology
  exact pasteIso (psiMinusUnnormalizedTwistIso T η n)
    (twistCommIso (determinantCharacter T η n) (Mirabolic.psiMinusCharacter T n)
      (isOpen_ker_determinantCharacter T η n) (Mirabolic.isOpen_ker_psiMinusCharacter T n))

/-- Normalized `Φ⁻` commutes with `η ∘ det`; its normalization twist commutes with it. -/
def phiMinusTwistIso (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    SmoothRep.twistFunctor (mirabolicCharacter T η (n + 1))
        (isOpen_ker_mirabolicCharacter T η (n + 1)) ⋙ Mirabolic.phiMinus.{uV, uF} T ψ n ≅
      Mirabolic.phiMinus T ψ n ⋙
        SmoothRep.twistFunctor (mirabolicCharacter T η n)
          (isOpen_ker_mirabolicCharacter T η n) := by
  letI := T.topology
  exact pasteIso (phiMinusUnnormalizedTwistIso T ψ η n)
    (twistCommIso (mirabolicCharacter T η n) (Mirabolic.phiMinusCharacter T n)
      (isOpen_ker_mirabolicCharacter T η n) (Mirabolic.isOpen_ker_phiMinusCharacter T n))

/-! ## Iteration, restriction and rank transport -/

/-- `(Φ⁻)^k` commutes with `η ∘ det`, by induction on `k`. -/
def phiMinusIterateTwistIso (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    (k : ℕ) →
      letI := T.topology
      SmoothRep.twistFunctor (mirabolicCharacter T η (n + k))
          (isOpen_ker_mirabolicCharacter T η (n + k)) ⋙
          phiMinusIterate.{uF, uV} T ψ n k ≅
        phiMinusIterate T ψ n k ⋙
          SmoothRep.twistFunctor (mirabolicCharacter T η n)
            (isOpen_ker_mirabolicCharacter T η n)
  | 0 => letI := T.topology; Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  | k + 1 => letI := T.topology
      pasteIso (phiMinusTwistIso T ψ η (n + k)) (phiMinusIterateTwistIso T ψ η n k)

/-- The mirabolic derivative `Ψ⁻ ∘ (Φ⁻)^k` commutes with `η ∘ det`. -/
def mirabolicDerivativeTwistIso (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n k : ℕ) :
    letI := T.topology
    SmoothRep.twistFunctor (mirabolicCharacter T η (n + k))
        (isOpen_ker_mirabolicCharacter T η (n + k)) ⋙
        mirabolicDerivative.{uF, uV} T ψ n k ≅
      mirabolicDerivative T ψ n k ⋙
        SmoothRep.twistFunctor (determinantCharacter T η n)
          (isOpen_ker_determinantCharacter T η n) := by
  letI := T.topology
  exact pasteIso (phiMinusIterateTwistIso T ψ η n k) (psiMinusTwistIso T η n)

/-- Restriction from `GL_(n+1)` to `P_(n+1)` carries `η ∘ det` to its restriction. -/
def generalLinearRestrictionTwistIso (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n : ℕ) :
    letI := T.topology
    SmoothRep.twistFunctor (determinantCharacter T η (n + 1))
        (isOpen_ker_determinantCharacter T η (n + 1)) ⋙
        generalLinearRestriction.{uF, uV} T n ≅
      generalLinearRestriction T n ⋙
        SmoothRep.twistFunctor (mirabolicCharacter T η n)
          (isOpen_ker_mirabolicCharacter T η n) := by
  letI := T.topology
  exact pullbackTwistIso (mirabolic n F.Carrier).subtype continuous_subtype_val
    (determinantCharacter T η (n + 1)) (isOpen_ker_determinantCharacter T η (n + 1))
    (isOpen_ker_mirabolicCharacter T η n)

/-- The positive derivative `Ψ⁻ ∘ (Φ⁻)^k ∘ Res` commutes with `η ∘ det`. -/
def generalLinearDerivativePositiveTwistIso (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (n k : ℕ) :
    letI := T.topology
    SmoothRep.twistFunctor (determinantCharacter T η (n + k + 1))
        (isOpen_ker_determinantCharacter T η (n + k + 1)) ⋙
        generalLinearDerivativePositive.{uF, uV} T ψ n k ≅
      generalLinearDerivativePositive T ψ n k ⋙
        SmoothRep.twistFunctor (determinantCharacter T η n)
          (isOpen_ker_determinantCharacter T η n) := by
  letI := T.topology
  exact pasteIso (generalLinearRestrictionTwistIso T η (n + k))
    (mirabolicDerivativeTwistIso T ψ η n k)

/-- The rank transport along `a = b` carries `η ∘ det` on `GL_a` to `η ∘ det` on `GL_b`. -/
def generalLinearRankCastTwistIso (T : F.TopologicalData)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) {a b : ℕ} (h : a = b) :
    letI := T.topology
    SmoothRep.twistFunctor (determinantCharacter T η a)
        (isOpen_ker_determinantCharacter T η a) ⋙
        generalLinearRankCast.{uF, uV} T h ≅
      generalLinearRankCast T h ⋙
        SmoothRep.twistFunctor (determinantCharacter T η b)
          (isOpen_ker_determinantCharacter T η b) := by
  letI := T.topology
  subst h
  exact Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

/-- Every feasible general-linear derivative commutes naturally with `η ∘ det`. -/
def generalLinearDerivativeTwistIso (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (η : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ) (N : ℕ) :
    (k : ℕ) → (hk : k ≤ N) →
      letI := T.topology
      SmoothRep.twistFunctor (determinantCharacter T η N)
          (isOpen_ker_determinantCharacter T η N) ⋙
          generalLinearDerivative.{uF, uV} T ψ N k hk ≅
        generalLinearDerivative T ψ N k hk ⋙
          SmoothRep.twistFunctor (determinantCharacter T η (N - k))
            (isOpen_ker_determinantCharacter T η (N - k))
  | 0, _ => letI := T.topology; Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  | k + 1, hk => letI := T.topology
      pasteIso (generalLinearRankCastTwistIso T η (Langlands.Derivative.rank_eq_of_succ_le hk))
        (generalLinearDerivativePositiveTwistIso T ψ η (N - (k + 1)) k)

end Langlands.AllFieldBZ.Derivative.CharacterTwist
