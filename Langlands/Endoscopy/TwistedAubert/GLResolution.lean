import Langlands.Endoscopy.TwistedAubert.TerminalSign
import Langlands.Endoscopy.TwistedAubert.GLChainProof
import Langlands.Representation.Aubert.SignedEffectivityProof
import Langlands.Representation.Smooth.Admissibility.FiniteLengthProof

/-! # The finite-length GL complex as a twisted trace diagram -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep CuspidalSupport
universe uF uE uV

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{uE} p}

/-- Data of the actual signed action on the cut complex of a finite-length
smooth representation, with the two functorial compatibilities. -/
structure GLComplex (D : E.TopologicalData) (n : ℕ) where
  θ : letI := D.topology; GeneralLinear n E.Carrier ≃ₜ* GeneralLinear n E.Carrier
  A : letI := D.topology; SmoothRep.{0,uE,max uE uV} ℂ (GeneralLinear n E.Carrier)
  finite : letI := D.topology; A.HasFiniteLength
  T : A ≃ₗ[ℂ] A
  ht : ∀ (g : GeneralLinear n E.Carrier) v, T (action D A g v) = action D A (θ g) (T v)
  m : Matches D θ
  c : Compatible D θ A T ht m
  laws : ActionLaws D θ A T ht m c

namespace GLComplex
variable {D : E.TopologicalData} {n : ℕ}

/-- The pinned GL twist gives the compatible signed operators by `glChain`. -/
def pinned (D : E.TopologicalData) {F : Type uF} [Field F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1) (n : ℕ) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    ∀ (hc : Continuous σ) (A : SmoothRep.{0,uE,max uE uV} ℂ (GeneralLinear n E.Carrier)),
      A.HasFiniteLength → ∀ T : A ≃ₗ[ℂ] A,
      (∀ g v, T (A.representation g v) =
        A.representation (glTwistContinuous σ n hσ hc g) (T v)) → GLComplex.{uE,uV} D n := by
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  intro hc A ha T ht
  have h := glChain.{uF,uE,max uE uV}.2 p E D F σ hσ n hc
  have hcpt := h.2.2 h.2.1 A T ht
  exact ⟨glTwistContinuous σ n hσ hc, A, ha, T, ht, h.2.1, hcpt.1, (hcpt.2 hcpt.1).2⟩

variable (X : GLComplex.{uE,uV} D n)

theorem admissible (k : ℕ) : letI := D.topology
    IsAdmissible (degreeRepresentation D (action D X.A) k) :=
  letI := D.topology
  glFiniteLengthAdmissibility E D n (degreeObject D X.A.representation k)
    (degree_hasFiniteLength.{uE,uV} E D X.A X.finite k)

/-- The signed action with its genuine degree representations and differential. -/
def traceDiagram : letI := D.topology
    TraceDiagram.{uE,max uE uV} (GeneralLinear n E.Carrier) :=
  letI := D.topology
  { V := (diagram D (action D X.A)).Degree
    ρ := degreeRepresentation D (action D X.A)
    adm := X.admissible
    d := differential D (action D X.A)
    op := signed D X.θ X.A X.T X.ht X.m X.c
    comm := fun k x => (X.laws k x).2.1 }

theorem equivariant (k : ℕ) : letI := D.topology
    ∀ g v, X.traceDiagram.op k (X.traceDiagram.ρ k g v) =
      X.traceDiagram.ρ k (X.θ g) (X.traceDiagram.op k v) :=
  fun g v => (X.laws k v).1 g

/-- A realization of the support by a finite-length quasicuspidal Levi source. -/
def Supported (B : BlockShape n) : Prop :=
  letI := D.topology
  ∃ σ : SmoothRep.{0,uE,max uE uV} ℂ (B.Levi E.Carrier),
    σ.HasFiniteLength ∧ IsLeviQuasicuspidal B σ.representation ∧
      IsSubquotient X.A ((D.normalizedParabolicInductionFunctor B).obj σ)

set_option maxHeartbeats 900000 in
theorem concentrated (B : BlockShape n) (hs : X.Supported B) :
    ConcentratedAt.{uE,uV} E D X.A (B.length - 1) := by
  let := D.topology
  obtain ⟨σ,hσ,hqc,hsub⟩ := hs
  by_cases hn : n = 0
  · subst n
    have hz : B.length = 0 := by
      have h := B.length_le
      omega
    rw [hz]
    exact ⟨by simp, by simp, fun k hk => degree_subsingleton D X.A.representation k hk⟩
  have hpos := Nat.pos_of_ne_zero hn
  have hbound := quasicuspidal_subquotient_hasJacquetBlockBound.{uE,uV} E D B σ hqc X.A hsub
  refine concentratedAt_of_associatedJacquet.{uE,uV} E D B hpos σ hσ hqc X.A X.finite hsub _
    (jacquetConcentratedAt_of_upperSingletonGraded.{uE,uV} D
      (LevisAssociated (F := E.Carrier) B) X.A _ ?_ ?_)
  · intro C hBC
    have hlen := hBC.length_eq
    have hC : HasJacquetBlockBound.{uE,uV} E D C X.A := by
      intro J hJ
      apply hbound J
      rwa [hlen]
    rw [hlen]
    intro S w hS hL hw
    exact ⟨fun hm => bundledSupportQuotient_injective_before_target.{uE,uV}
      D X.A C S w hw hC hS hL hm,
      fun k hk => bundledSupportQuotient_exact_below_target.{uE,uV}
        D X.A C S w hw hC hS hL k hk⟩
  · intro k hk C _
    apply (jacquetDegree_subsingleton_iff.{uE,max uE uV} D C X.A.representation k).mp
    exact jacquet_degree_subsingleton_of_aboveSupport.{uE,uV} E D B C X.A
      (degreesVanishAboveSupport_of_jacquetBlockBound.{uE,uV} E D B hpos X.A hbound) k hk

theorem exactBelow (B : BlockShape n) (hs : X.Supported B) :
    letI := D.topology
    X.traceDiagram.ExactBelow (B.length - 1) := by
  let := D.topology
  have h := X.concentrated B hs
  intro i hi
  cases i with
  | zero => exact (LinearMap.ker_eq_bot.mpr (h.1 hi)).symm
  | succ j => exact h.2.1 j hi

theorem vanishes (B : BlockShape n) (hs : X.Supported B) (k : ℕ) (hk : B.length - 1 < k) :
    letI := D.topology
    Subsingleton (X.traceDiagram.V k) :=
  (X.concentrated B hs).2.2 k hk

end GLComplex
end Langlands.Endoscopy.TwistedAubert
