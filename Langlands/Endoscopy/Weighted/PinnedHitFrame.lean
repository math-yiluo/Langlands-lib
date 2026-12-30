import Langlands.Endoscopy.Weighted.PinnedIntegralSupport
import Langlands.Endoscopy.Weighted.PinnedFrameCovers
import Langlands.Endoscopy.Weighted.DiagramFrameLowerRows

/-! # Descent and common covering representatives at a hit on the unit -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
attribute [local instance] affineSource affineTarget affineEndo affineFixed

universe v e a b d
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular}
namespace PinnedArgument
attribute [instance] affG
variable (A : PinnedArgument.{v,e,a,b,d} P j)

/-- A diagram point meeting the unit up to conjugacy, its surviving twist
and a common smaller covering Levi for all the twists in this descent. -/
structure HitFrame (I : DiagramJordan A.D A.point) where
  x : A.C.O.diagramLocus A.point
  hit : ∃ g, P.R.space.conj g (A.L.rowEquiv A.q A.pin A.row x).val ∈ P.R.coset
  Q : DiagramFrame A.D
  K : A.L.CompactFamily A.q A.pin I x Q
  survives : K.pairs.survives (K.twistIndex x)
  R : K.Descent ⟨K.twistIndex x, survives⟩
  B : R.Covers

/-- The decomposition can be chosen before passing to the matching point. -/
theorem exists_hitFrame (I : DiagramJordan A.D A.point) {δ : P.R.X} (hδ : δ ∈ P.locus j)
    (hit : ∃ g, P.R.space.conj g δ ∈ P.R.coset) :
    ∃ H : A.HitFrame I, (A.L.rowEquiv A.q A.pin A.row H.x).val = δ := by
  obtain ⟨x, hx⟩ := (A.L.rowEquiv A.q A.pin A.row).surjective ⟨δ, hδ⟩
  have he : (A.L.rowEquiv A.q A.pin A.row x).val = δ := congrArg Subtype.val hx
  obtain ⟨Q, hQ⟩ := x.property
  obtain ⟨K⟩ := A.L.family_at A.q A.pin A.row A.norms I x Q hQ
  have hm : ∃ g, P.R.space.conj g (A.L.rowEquiv A.q A.pin A.row x).val ∈ P.R.coset := he ▸ hit
  have hs := (K.count A.row A.norms x).2.2.resolve_left (fun h => by
    obtain ⟨g, hg⟩ := hm
    exact h.2 g hg)
  obtain ⟨R⟩ := K.exists_descent ⟨_, hs.1⟩ A.norms
  obtain ⟨B⟩ := R.exists_covers
  exact ⟨⟨x, hm, Q, K, hs.1, R, B⟩, he⟩

theorem hit_decomposition {δ : P.R.X} (hδ : δ ∈ P.locus j)
    (hit : ∃ g, P.R.space.conj g δ ∈ P.R.coset) :
    ∃ I : DiagramJordan A.D A.point, ∃ H : A.HitFrame I,
      (A.L.rowEquiv A.q A.pin A.row H.x).val = δ := by
  have hc : IsCompactElement A.point := by
    by_contra hn
    obtain ⟨x, hx, he⟩ := (A.L.locus A.q A.row).le hδ
    obtain ⟨g, hg⟩ := hit
    rw [← he] at hg
    exact (A.L.noncompact A.q hn).1 x hx g hg
  obtain ⟨f⟩ := A.L.regular_of_match A.q A.row ⟨_, hδ⟩
  obtain ⟨I⟩ := (diagramJordan A.C.Z A.point (A.L.rational _) hc f.endoscopic).1
  exact ⟨I, A.exists_hitFrame I hδ hit⟩

namespace HitFrame
variable {A} {I : DiagramJordan A.D A.point} (H : A.HitFrame I)

abbrev family := H.R.common.lowerFamily H.R.placement.lower
abbrev X := H.R.placement.lower.Classes
abbrev n := Nat.card {k // H.K.pairs.survives k}

theorem count :
    let m := A.L.diagramIndex A.q A.pin H.x
    m ≠ 0 ∧ Nat.card (H.K.fibre H.x) * m = H.n ∧ Nat.card (H.K.fibre H.x) = H.n / m := by
  have h := H.K.count A.row A.norms H.x
  obtain ⟨g, hg⟩ := H.hit
  exact ⟨h.1, (h.2.2.resolve_left (fun z => z.2 g hg)).2⟩

include H in
theorem torsion : (A.C.O.diagramLocus I.ε).Nonempty :=
  ⟨_, H.Q, H.K.log.joins H.K.joins⟩

include H in
theorem regular : Nonempty (RegularDiagramFibre A.C.O A.point) :=
  A.L.regular_of_match A.q A.row ⟨_, (A.L.rowEquiv A.q A.pin A.row H.x).property⟩

/-- Every original label meeting the unit occurs in these smaller Levi
rows, with the component count computed in the original groups. -/
theorem represented (r : P.Rep j) (hit : ∃ g, P.R.space.conj g ((P.sums j).δ r) ∈ P.R.coset) :
    let m := ((P.sums j).connected r).relIndex (P.R.space.centralizer ((P.sums j).δ r))
    r ∈ Set.range H.family.classes.label ∧
      Nat.card {q // H.family.classes.label q = r} * m = H.n ∧
      Nat.card {q // H.family.classes.label q = r} = H.n / m := by
  have hr : r ∈ Set.range H.family.classes.label := by
    by_contra hn
    obtain ⟨g, hg⟩ := hit
    exact H.family.classes.misses r (fun q hq => hn ⟨q, hq⟩) g hg
  exact ⟨hr, H.family.count r hr⟩

end HitFrame
end PinnedArgument
end Langlands.Endoscopy.Weighted.Unramified
