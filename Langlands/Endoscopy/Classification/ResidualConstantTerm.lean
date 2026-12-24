import Langlands.Endoscopy.Classification.ResidualSplitting
import Langlands.Endoscopy.Classification.LocalCharacterSupport
import Langlands.Endoscopy.Classification.InductionCoordinates
import Langlands.Endoscopy.Generic.ExternalTraceProof
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

/-! # Character of proper induction on the residual support -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction
open MeasureTheory HarmonicAnalysis SimultaneousTransfer ECR.Parabolic
open scoped Classical
universe u v w i g r o l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    (p : B.ProperInduction x) (T : B.GeneralLinear)

abbrev GLProduct := ∀ j, (T.group (B.C.dim (p.gl j))).X

abbrev glModel := FiniteTensor.external fun j =>
  ((T.group (B.C.dim (p.gl j))).model (T.rep (p.gl j))).representation

theorem glModel_admissible : IsAdmissible (p.glModel T) :=
  FiniteTensor.isAdmissible_external _ fun j => (T.rep (p.gl j)).property

theorem inducing_admissible (c : p.Class) : IsAdmissible (p.inducing T c) :=
  TwoFactorExternalTensor.admissible _ _ (p.glModel_admissible T) c.val.property

variable (P : ParabolicModel (B.group x).X (p.Levi T))
    {A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks} {I : p.MatrixOfClasses}
    (J : Induction A B.S (B.P p.residual) (B.P x) I)

theorem ind_admissible (hc : CompactSpace (Langlands.Induction.LeftQuotient P.P))
    (c : p.Class) : IsAdmissible (p.ind T P c) :=
  P.admissible_ind hc (p.inducing_admissible T c)

/-- A full character identity suffices for finite generation by common zeros. -/
theorem inductionTrace_of_formula (hi : ∀ c : p.Class, IsAdmissible (p.ind T P c))
    (he : ∀ (c : p.Class) (f : B.S.Test (B.P x).group),
      Character.distribution (B.group x).haar (p.ind T P c) (hi c) f =
        ∑ j, A.theta ((J.ct f).gl j) * B.S.theta (B.P p.residual).group c.val ((J.ct f).rest j)) :
    p.InductionTrace T P J where
  admissible := hi
  finite c := (B.Y.supported_of_realize (B.P x).group (hi c) (I c.val)
    (fun f => (he c f).trans (J.trace c.val f).symm)).finite
  trace := he

private theorem binary_trace {G H : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (f : SchwartzBruhat (G × H)) {n : ℕ} (u : Fin n → SchwartzBruhat G)
    (b : Fin n → SchwartzBruhat H) (he : ∀ y, f y = ∑ j, u j y.1 * b j y.2)
    {V Z : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H Z) (hρ : IsAdmissible ρ)
    (hσ : IsAdmissible σ) (ha : IsAdmissible (Langlands.Induction.BinaryTensor.external ρ σ)) :
    Character.distribution (μ.prod ν) (Langlands.Induction.BinaryTensor.external ρ σ) ha f =
      ∑ j, Character.distribution μ ρ hρ (u j) * Character.distribution ν σ hσ (b j) :=
  Generic.externalTrace μ ν f u b he ρ σ hρ hσ ha

variable [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
  [SecondCountableTopology (B.group p.residual).X]
  [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]

/-- The ordinary constant term in product coordinates and its factorization
against the GL tests of the formal induction matrix. -/
structure ConstantTerm where
  dg : Measure (p.GLProduct T)
  [haar : dg.IsHaarMeasure]
  coords : P.Coordinates (dg.prod (B.group p.residual).haar)
  gl : A.Test → SchwartzBruhat (p.GLProduct T)
  character : ∀ u, Character.distribution dg (p.glModel T) (p.glModel_admissible T) (gl u) = A.theta u
  expansion : ∀ (f : B.S.Test (B.P x).group) (y : p.Levi T),
    coords.constant f y = ∑ j, gl ((J.ct f).gl j) y.1 * ((J.ct f).rest j).val y.2

namespace ConstantTerm
variable {p T P J} (C : p.ConstantTerm T P J)
attribute [local instance] haar

set_option maxHeartbeats 500000 in
include C in
/-- Apply the ordinary formula and the product trace identity to the same test. -/
theorem trace (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (c : p.Class) (f : B.S.Test (B.P x).group) (hi : IsAdmissible (p.ind T P c)) :
    Character.distribution (B.group x).haar (p.ind T P c)
        hi f =
      ∑ j, A.theta ((J.ct f).gl j) *
        B.S.theta (B.P p.residual).group c.val ((J.ct f).rest j) := by
  have eq := C.coords.trace (ρ := p.inducing T c) ord (p.inducing_admissible T c) f
  unfold ind at hi ⊢
  have ei := eq hi
  refine ei.trans ?_
  have e := binary_trace C.dg (B.group p.residual).haar (C.coords.constant f)
    (fun j => C.gl ((J.ct f).gl j)) (fun j => (J.ct f).rest j) (C.expansion f)
    (p.glModel T) ((B.group p.residual).model c.val).representation
    (p.glModel_admissible T) c.val.property (p.inducing_admissible T c)
  unfold inducing
  refine e.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C.character]
  rfl

include C in
/-- The row on the full test space simultaneously supplies finite length.
No positivity or integrality of its coefficients is needed. -/
theorem inductionTrace (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) :
    p.InductionTrace T P J := by
  have hi := p.ind_admissible T P C.coords.compact
  exact p.inductionTrace_of_formula T P J hi fun c f => C.trace ord c f (hi c)

include C in
/-- Unitarity of the inducing blocks and the smaller packet suffices for the
actual finite splitting, assuming preservation of forms by induction. -/
theorem unmarked (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (forms : T.InductionPreservesForms) (hn : P.Normalized (B.group x))
    (hu : ∀ j, (T.group (B.C.dim (p.gl j))).Unitary (T.rep (p.gl j)))
    (hy : B.UnitaryMembers p.residual) : Nonempty (p.Unmarked T P I) :=
  (C.inductionTrace ord).unmarked_of_unitary (forms x p.residual p.t p.gl P hn hu hy)

end ConstantTerm
end Langlands.Endoscopy.Classification.PacketTable.ProperInduction
