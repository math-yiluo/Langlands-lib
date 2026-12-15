import Langlands.Endoscopy.Classification.StandardDegree
import Langlands.Weil.Local.Assembly

/-! # Stages of induction on the standard degree in AGIKMS §1.10 -/

namespace Langlands.Endoscopy.Classification

universe u

/-- Predicates for a common packet assignment. The fields name propositions,
without supplying proofs or constructing any packet. -/
structure Claims (W : Type u) [Group W] [TopologicalSpace W] where
  paired : ∀ G : Index (Quadratic W), G.Param → Prop
  ecr1 : ∀ G : Index (Quadratic W), G.Param → Prop
  ecr2 : ∀ G : Index (Quadratic W), G.Param → Prop
  alir : ∀ G : Index (Quadratic W), G.Param → Prop
  multiplicityFree : ∀ G : Index (Quadratic W), G.Param → Prop
  temperedMembers : ∀ G : Index (Quadratic W), G.Param → Prop
  /-- All presentations of Theorem 1.10.5(2), all Levi members, summands and u. -/
  scalarLIR : ∀ G : Index (Quadratic W), G.Param → Prop
  /-- Multiplicity-free induction from each member, in the range of the bridge. -/
  inductionFree : ∀ G : Index (Quadratic W), G.Param → Prop
  /-- Disjoint constituent sets for inequivalent inducing representations. -/
  disjoint : ∀ G : Index (Quadratic W), G.Param → Prop
  unitary : ∀ G : Index (Quadratic W), G.Param → Prop
  restrictedComparison : Index (Quadratic W) → Prop
  unitarityInput : Index (Quadratic W) → Prop
  spectral : Index (Quadratic W) → Prop

namespace Claims
variable {W : Type u} [Group W] [TopologicalSpace W] (C : Claims W)

/-- A packet with pairing and both endoscopic character relations. -/
def Character (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  C.paired G ψ ∧ C.ecr1 G ψ ∧ C.ecr2 G ψ

/-- Add the distributional relation. -/
def Relations (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  C.Character G ψ ∧ C.alir G ψ

def AllParameters (G : Index (Quadratic W)) : Prop := ∀ ψ, C.Relations G ψ

def SmallerPackets (G : Index (Quadratic W)) : Prop :=
  ∀ H, Index.Smaller H G → C.AllParameters H

/-- The two ranges of Hypothesis 1.10.4. -/
def Hypothesis1104 (G : Index (Quadratic W)) : Prop :=
  (∀ ψ, G.Tempered ψ → C.Relations G ψ) ∧ C.SmallerPackets G

/-- The residual classical part of the proper Levi inputs. -/
def LeviPackets (G : Index (Quadratic W)) : Prop :=
  ∀ M : G.ProperLevi, C.AllParameters M.residual

/-- Stronger output of the tempered stage, including the subset condition of §5. -/
def TemperedStage (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, G.Tempered ψ → C.Relations G ψ ∧ C.multiplicityFree G ψ ∧ C.temperedMembers G ψ

/-- Hypothesis 5.1.1 includes other families of equal degree. -/
def Hypothesis511 (G : Index (Quadratic W)) : Prop :=
  ∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ ψ, H.Tempered ψ →
    C.Character H ψ ∧ C.multiplicityFree H ψ ∧ C.temperedMembers H ψ

/-- The two parts of Theorem 1.10.5 at the level of named assertions. -/
def CoStage (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, G.CoTempered ψ → C.Character G ψ ∧ C.multiplicityFree G ψ ∧ C.scalarLIR G ψ

/-- The conditional source step in isolation. -/
def CoStep : Prop := ∀ G, C.Hypothesis1104 G → C.CoStage G

def BridgeInputs (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, G.CoTempered ψ → C.inductionFree G ψ ∧ C.disjoint G ψ

def CoRelations (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, G.CoTempered ψ → C.Relations G ψ

def UnitaryStage (G : Index (Quadratic W)) : Prop := ∀ ψ, C.unitary G ψ

/-- The complete output at one index, available only below the current degree. -/
def Conclusion (G : Index (Quadratic W)) : Prop :=
  C.restrictedComparison G ∧ C.TemperedStage G ∧ C.Hypothesis1104 G ∧ C.LeviPackets G ∧
  C.Hypothesis511 G ∧ C.CoStage G ∧ C.CoRelations G ∧ C.AllParameters G ∧
  C.unitarityInput G ∧ C.UnitaryStage G ∧ C.spectral G

def Below (G : Index (Quadratic W)) : Prop := ∀ H, Index.Smaller H G → C.Conclusion H

/-- Sufficient hypotheses for simultaneous induction. Each field lists all the
inductive information offered to that step at the current and smaller degrees. -/
structure Steps : Prop where
  restricted : ∀ G, C.Below G → C.restrictedComparison G
  tempered : ∀ G, C.Below G → C.restrictedComparison G → C.TemperedStage G
  co : ∀ G, C.Hypothesis1104 G → C.LeviPackets G → C.Hypothesis511 G → C.CoStage G
  prepare : ∀ G, C.Hypothesis1104 G → C.CoStage G → C.BridgeInputs G
  bridge : ∀ G, C.Hypothesis1104 G → C.CoStage G → C.BridgeInputs G → C.CoRelations G
  general : ∀ G, C.Below G → C.restrictedComparison G → C.TemperedStage G →
    C.CoStage G → C.CoRelations G → ∀ ψ, ¬ G.Tempered ψ → ¬ G.CoTempered ψ → C.Relations G ψ
  late : ∀ G, C.Below G → C.AllParameters G → C.unitarityInput G
  unitarity : ∀ G, C.Below G → C.AllParameters G → C.unitarityInput G → C.UnitaryStage G
  finalComparison : ∀ G, C.Below G → C.restrictedComparison G → C.AllParameters G →
    C.UnitaryStage G → C.spectral G

end Claims

/-- Conditional assembly for a fixed base Weil group. -/
def StagedInductionStatement (W : Type u) [Group W] [TopologicalSpace W] : Prop :=
  StandardDescentStatement (Quadratic W) → ∀ C : Claims W, C.Steps → ∀ G, C.Conclusion G

section Examples
open Index
variable {W : Type u} [Group W] [TopologicalSpace W] (C : Claims W)

example (step : C.CoStep) :
    ∀ G, C.Hypothesis1104 G → C.LeviPackets G → C.Hypothesis511 G → C.CoStage G :=
  fun G h _ _ => step G h

example (h : C.Hypothesis1104 (splitEven 2)) (d : StandardDescentStatement (Quadratic W)) :
    C.AllParameters (splitEven 1) := h.2 _ (d.2 _ splitFourLevi).1

example (h : C.Hypothesis1104 (splitEven 2)) : C.AllParameters (sp 1) :=
  h.2 _ (show 3 < 4 by decide)

example (h : C.Hypothesis511 (splitEven 2)) (ψ : (oddSO 2 : Index (Quadratic W)).Param)
    (ht : (oddSO 2).Tempered ψ) : C.Character (oddSO 2) ψ :=
  (h (oddSO 2) (le_refl 4) ψ ht).1

open Langlands.Weil.Local in
example {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (R : Claims (localWeilGroup F)) (s : R.Steps)
    (d : StandardDescentStatement (Quadratic (localWeilGroup F)))
    (assemble : StagedInductionStatement (localWeilGroup F)) :
    R.Conclusion (splitEven 2) := assemble d R s (splitEven 2)

end Examples
end Langlands.Endoscopy.Classification
