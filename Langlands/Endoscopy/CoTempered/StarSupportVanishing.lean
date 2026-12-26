import Langlands.Endoscopy.CoTempered.StarMiddleImage
import Langlands.Representation.Aubert.General.ParabolicSupportFiltration
import Langlands.Representation.Filtration.SingleSurvivingGrade

/-! # Support grades meeting a proper general linear radical -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient
universe t v k i g r o u

namespace TableLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n)

/-- Projection to the Levi preserves the intersection of the parabolic
with its conjugate by `w`. -/
def ProjectsAt (w : (B.Y.group H).X) : Prop :=
  ∀ q : L.P, w⁻¹ * (q : (B.Y.group H).X) * w ∈ L.P →
    w⁻¹ * ((L.decomp.projection q : L.M) : (B.Y.group H).X) * w ∈ L.P

/-- Conjugation into the ambient unipotent radical on a proper general
linear block radical in the inducing Levi. -/
def CutsBlock (w : (B.Y.group H).X) : Prop :=
  ∃ (C : BlockShape n) (a : GeneralLinear n E), C.parabolic E ≠ ⊤ ∧
    ∀ x ∈ C.conjugateUnipotent a,
      w * (L.equiv.symm (x,1) : (B.Y.group H).X) * w⁻¹ ∈ L.U

/-- The support filtration of the actual Jacquet module of the induction. -/
def supportSeries {B : PacketTable.{t,v,k,i,g,max g r,o} K} {H H' : B.C.G}
    (L : TableLevi B E H H' n) {m : ℕ} (s : Geometric.OrderedDoubleCosets L.P L.P m)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H') :
    ObjectRepFiltration (jacquet L (L.induced Y τ)).obj m :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  (jacquetSupportFiltration.{g,max g r} L.decomp L.closed L.decomp L.closed s).atObject
    ((L.tensorLeft Y).obj ((B.Y.group H').model τ))

end TableLevi

/-- Supercuspidality kills every support grade meeting the radical of a proper
block parabolic as above, under the projection and topology hypotheses. -/
def StarSupportVanishingStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} [SigmaCompactSpace (B.Y.group H).X] {n : ℕ} (L : TableLevi B E H H' n)
    {m : ℕ} (s : Geometric.OrderedDoubleCosets L.P L.P m)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H') (j : Fin m),
    L.InductionTopology → Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
    GeneralLinear.IsSupercuspidal Y.representation →
    L.ProjectsAt (s.representative j) → L.CutsBlock (s.representative j) →
    Subsingleton ((L.supportSeries s Y τ).gradedRepresentation j)

end Langlands.Endoscopy.CoTempered
