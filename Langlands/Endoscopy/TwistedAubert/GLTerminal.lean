import Langlands.Endoscopy.TwistedAubert.GLResolution
import Langlands.Representation.Aubert.SupportSign
import Langlands.Representation.Smooth.IrreducibleClassDetection

/-! # The irreducible quotient of the twisted GL complex -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep CuspidalSupport
open SmoothRep.IrreducibleOperator
universe uE uV

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{uE} p}
  {D : E.TopologicalData} {n : ℕ} (X : GLComplex.{uE,uV} D n)

/-- Degree `k` modulo the incoming boundaries. -/
def last (k : ℕ) : letI := D.topology
    FiniteLengthObject.{0,uE,max uE uV} ℂ (GeneralLinear n E.Carrier) :=
  letI := D.topology
  terminalObject.{uE,uV} E D X.A X.finite k

/-- The quotient intertwiner, including the identity in degree zero. -/
def projection : letI := D.topology
    ∀ k, (X.traceDiagram.ρ k).IntertwiningMap (X.last k).val.representation := by
  letI := D.topology
  intro k
  cases k with
  | zero => exact Representation.IntertwiningMap.id (X.traceDiagram.ρ 0)
  | succ i => exact SmoothRep.hom (cokernelπ (finiteDifferential.{uE,uV} E D X.A X.finite i))

theorem resolves_of_exactBelow (k : ℕ) : letI := D.topology
    X.traceDiagram.ExactBelow k → X.traceDiagram.Resolves k (X.projection k) := by
  let := D.topology
  intro he
  refine ⟨he, ?_⟩
  cases k with
  | zero => exact ⟨(LinearMap.ker_eq_bot.mpr Function.injective_id).symm, Function.surjective_id⟩
  | succ i =>
    let d := finiteDifferential.{uE,uV} E D X.A X.finite i
    exact ⟨(Submodule.ker_mkQ (SmoothRep.hom d).range.toSubmodule).symm,
      SmoothRep.mkQ_surjective _ (SmoothRep.hom d).range⟩

theorem resolves (B : BlockShape n) (hs : X.Supported B) : letI := D.topology
    X.traceDiagram.Resolves (B.length - 1) (X.projection _) :=
  X.resolves_of_exactBelow _ (X.exactBelow B hs)

theorem exists_support (hn : 0 < n) : letI := D.topology
    Representation.IsIrreducible X.A.representation → ∃ B, X.Supported B := by
  let := D.topology
  intro hA
  obtain ⟨B, σ, hσ, hqc, j, hj⟩ :=
    normalizedQuasicuspidalEmbedding.{uE,max uE uV} E D n hn X.A hA
  let M := normalizedInducedFiniteLengthObject.{uE,uV} E D B σ (hasFiniteLength_of_isIrreducible hσ)
  exact ⟨B, σ, hasFiniteLength_of_isIrreducible hσ, hqc,
    (mem_support_compositionFactors_iff_isSubquotient M X.A hA).mp
      (mem_support_compositionFactors_of_injective X.A M.val hA M.property j hj)⟩

private theorem zero_class (Y : GLComplex.{uE,uV} D 0) : letI := D.topology
    alternatingOperator.{uE,uV} E D 0 (GeneralLinear.finiteLengthClass 0 E.Carrier Y.A Y.finite) =
    FiniteLengthGrothendieckGroup.ofObject (Y.last 0) := by
  let := D.topology
  let : Fintype (BlockShape 0) := Fintype.ofFinite _
  let : IsEmpty (Fin (0 - 1)) := ⟨fun i => i.elim0⟩
  let : Unique (Finset (Fin (0 - 1))) := ⟨⟨∅⟩, fun s => Finset.eq_empty_of_isEmpty s⟩
  let : Unique (BlockShape 0) := (BlockShape.cutEquiv 0).unique
  let : Unique {s : Finset (Fin (0 - 1)) // s.card = 0} :=
    ⟨⟨⟨∅, rfl⟩⟩, fun s => Subtype.ext (Finset.card_eq_zero.mp s.property)⟩
  change _ = FiniteLengthGrothendieckGroup.ofObject (finiteDegree.{uE,uV} E D Y.A Y.finite 0)
  rw [alternatingOperator_finiteLengthClass, degree_class, Fintype.sum_unique,
    Fintype.sum_unique, Nat.zero_sub, pow_zero, one_smul, finiteTerm_class]
  rw [Subsingleton.elim (shape (n := 0) _) (default : BlockShape 0)]

theorem signed_class (B : BlockShape n) (hs : X.Supported B) : letI := D.topology
    ((-1 : ℤ) ^ (n - B.length)) • alternatingOperator.{uE,uV} E D n
      (GeneralLinear.finiteLengthClass n E.Carrier X.A X.finite) =
    FiniteLengthGrothendieckGroup.ofObject (X.last (B.length - 1)) := by
  let := D.topology
  by_cases hn : n = 0
  · subst n
    have h : B.length = 0 := Nat.eq_zero_of_le_zero B.length_le
    rw [h, Nat.zero_sub, pow_zero, one_smul]
    exact zero_class X
  have hpos := length_pos_of_pos B (Nat.pos_of_ne_zero hn)
  have hle := B.length_le
  have h := signed_alternating_terminal_class.{uE,uV} E D (B.length - 1) (by omega)
    X.A X.finite (X.concentrated B hs)
  rwa [Nat.sub_add_cancel hpos] at h

set_option maxHeartbeats 800000 in
theorem irreducible_last (B : BlockShape n) (hs : X.Supported B) : letI := D.topology
    Representation.IsIrreducible X.A.representation →
    Representation.IsIrreducible (X.last (B.length - 1)).val.representation := by
  let := D.topology
  intro hA
  obtain ⟨τ,hτ,he⟩ := irreducibleImage.{uE,uV} E D n X.A hA
  have hc := (X.signed_class B hs).symm
  let Z := X.last (B.length - 1)
  have ht := hasFiniteLength_of_isIrreducible hτ
  have hne := ofRepresentation_ne_neg_irreducible Z.val τ Z.property hτ ht
  refine isIrreducible_of_class_eq_irreducible Z.val τ Z.property hτ ht ?_
  dsimp only at he
  rcases he with he | he <;> rw [he] at hc <;>
    rcases neg_one_pow_eq_or ℤ (n - B.length) with h | h <;>
    simp only [h, one_smul, neg_smul, neg_neg] at hc
  · exact hc
  · exact (hne hc).elim
  · exact (hne hc).elim
  · exact hc

/-- A nonzero comparison on the terminal quotient already gives a resolution
of any irreducible target. -/
theorem resolves_comp (B : BlockShape n) (hs : X.Supported B) {Y : Type*}
    [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (GeneralLinear n E.Carrier) Y} :
    letI := D.topology
    Representation.IsIrreducible X.A.representation → π.IsIrreducible →
    ∀ t : (X.last (B.length - 1)).val.representation.IntertwiningMap π,
      t ≠ 0 → X.traceDiagram.Resolves (B.length - 1) (t.comp (X.projection _)) := by
  let := D.topology
  intro hA hπ t ht
  have := X.irreducible_last B hs hA
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero t).resolve_right ht
  obtain ⟨he,hk,hq⟩ := X.resolves B hs
  refine ⟨he, hk.trans ?_, hb.2.comp hq⟩
  ext v
  change X.projection _ v = 0 ↔ t (X.projection _ v) = 0
  rw [← map_zero t, hb.1.eq_iff]

end Langlands.Endoscopy.TwistedAubert.GLComplex
