import Langlands.Endoscopy.Classification.AubertOriented

/-! # Common parabolic charts for principal and ordered Aubert transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis TwistedAubert PrincipalCuts Aubert.General BaseChange
open scoped Classical
universe u v w i g r o a b d

namespace LocalGroup.Cuts
variable {L : LocalGroup.{g}} {I : Type} {H : OpenSubgroup L.X} (C : Cuts.{g,r} L H I)

/-- The component cut at the identity, with the same Levi measure and
the same restricted representations. -/
def ordinary (h : H = L.identity) (j : I) : Ordinary.{g,r} L := by
  subst H
  exact {
    na := (C.cut j).na
    P := (C.cut j).P
    M := (C.cut j).M
    U := (C.cut j).U
    h := (C.cut j).decomp
    closed := (C.cut j).closedU
    closedM := (C.cut j).closedM
    μ := (C.cut j).dm
    haar := (C.cut j).haarM
    adm := C.admissible j
    indAdm := C.induced j }

theorem ordinary_same (h : H = L.identity) (j : I) :
    C.SameParabolic h j (C.ordinary h j) := by
  subst H
  exact ⟨rfl, rfl, rfl⟩

theorem ordinary_unimodular (h : H = L.identity) (j : I) :
    letI := (C.ordinary h j).na
    IsUnimodularModulus (C.ordinary h j).U (C.ordinary h j).closed := by
  subst H
  exact (C.cut j).unimodular

include C in
theorem connected_secondCountable (h : H = L.identity) (j : I) :
    SecondCountableTopology (connected L).X := by
  subst H
  exact (C.cut j).sc

/-- On tests of the connected group use the chart's constant term before
precomposition with restriction from the full group. -/
def ordinaryConstant (h : H = L.identity) (j : I) : (C.ordinary h j).Constant := by
  subst H
  letI := (C.cut j).sc
  letI := (C.cut j).lcM
  exact {
    data := {
      chart := (C.cut j).chart
      inclusion := fun m => ((C.cut j).embedding m).trans ((C.cut j).inclusion m).symm
      measures := (C.cut j).iwasawa
      constant := (C.cut j).chart.constantTest 1 (by exact continuous_const)
      formula := fun _ _ => rfl }
    diagonal := (C.cut j).inclusion
    radical := (C.cut j).radical }

theorem ordinary_constant_term (h : H = L.identity) (j : I)
    (v : L.Irr.{g,r} →₀ ℂ) (f : SchwartzBruhat L.X) :
    (C.ordinary h j).jacSum v ((C.ordinaryConstant h j).data.constant (restrict L f)) =
      C.levi j v ((C.cut j).constant f) := by
  subst H
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hu hv => simp [hu, hv]
  | single π z =>
    simp only [Ordinary.jacSum, levi, Finsupp.linearCombination_single,
      Pi.smul_apply, LinearMap.smul_apply]
    rfl

end LocalGroup.Cuts

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

namespace Transfers.OrderedCuts
variable (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))

/-- Pull a standard label back to its ambient index. Extend to the whole
label type by using the empty flag outside the standard subset. -/
def ambientIndex (q : Label x.G) : Z.P :=
  (Z.principalLabels e).val.symm
    (if h : q ∈ standard x.G then ⟨q, h⟩ else
      ⟨(∅, false), by simp [standard, reflect, weyl, middle]⟩)

theorem ambientIndex_label (j : Z.P) :
    Z.ambientIndex e ((Z.principalLabels e).val j).val = j := by
  simp [ambientIndex, ((Z.principalLabels e).val j).property]

def ordinaryChart (q : Label x.G) : Ordinary.{g,r} (B.group x) :=
  Z.ambient.ordinary (B.acting_zero x) (Z.ambientIndex e q)

theorem connected_secondCountable (e : Z.rows.Relabel (D.packetRows x 0)) :
    SecondCountableTopology (connected (B.group x)).X :=
  Z.ambient.connected_secondCountable (B.acting_zero x) (Z.ambientIndex e (∅, false))

end Transfers.OrderedCuts

namespace GLComparison

/-- The twisted cuts and the orbital rows over fixed ordinary charts. -/
structure PrincipalExtension (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0)) where
  cut : ∀ s, reflect s = s → Y.CutLevi s
  rows : Set (Row (D.gl x).glGroup (connected (B.group x)) (D.gl x).twist)
  levis : ∀ s hs b, Set (Row (cut s hs).M (Z.ordinaryChart e (project x.G s b)).levi (cut s hs).τ)

namespace PrincipalExtension
variable {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}
    (A : Y.PrincipalExtension Z e)

def data : Y.PrincipalData where
  ordinary := Z.ordinaryChart e
  descent := fun q => Z.ambient.ordinaryConstant (B.acting_zero x) (Z.ambientIndex e q)
  cut := A.cut
  rows := A.rows
  levis := A.levis

theorem unimodular (q : Label x.G) :
    letI := (A.data.ordinary q).na
    IsUnimodularModulus (A.data.ordinary q).U (A.data.ordinary q).closed :=
  Z.ambient.ordinary_unimodular (B.acting_zero x) (Z.ambientIndex e q)

theorem normalized (M : B.Models) {J : B.Duality} (hJ : J = B.duality M)
    (hi : M.Induction x 0 Z.ambient) : A.data.Normalized J := by
  apply A.data.normalized_of_packetRows M hJ Z hi e
  intro j
  simp only [data, Transfers.OrderedCuts.ordinaryChart, Z.ambientIndex_label e j]
  exact Z.ambient.ordinary_same (B.acting_zero x) j

end PrincipalExtension
end GLComparison
end PacketTable
end Langlands.Endoscopy.Classification
