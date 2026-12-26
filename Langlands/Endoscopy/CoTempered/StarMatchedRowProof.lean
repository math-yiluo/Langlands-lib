import Langlands.Endoscopy.CoTempered.StarMatchedRow

/-! # Matching the Jacquet operators to the assigned packet rows: the proof -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates StarBounded
open scoped Classical
universe u g r i o w t v k a l s

/-- The inverse of the permutation of all irreducible classes of a packet
table that applies a duality on each group. The duality is injective on
every group by definition; surjectivity is assumed, so each fibre map is a
bijection. -/
private def inverseDuality {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (J : B.Duality) (hs : ∀ H, Function.Surjective (J.dual H)) :
    Equiv.Perm (TableIrr B) :=
  (Equiv.sigmaCongrRight fun H => Equiv.ofBijective (J.dual H) ⟨J.injective H, hs H⟩).symm

theorem starMatchedRow : StarMatchedRowStatement.{u,g,r,i,o,w,t,v,k,a,l,s} := by
  intro lem crit V _ _ L G ht bij spec Λ S A U H W _ names R F c surj
  -- The bounded Jacquet construction at the field tag `G.extension`.
  obtain ⟨paired, hgood, tableFor⟩ :=
    lem.table lem.spectral lem.independence crit L G G.extension ht bij spec
  -- The assigned family restricted to the degree range.
  let U' := family U
  have assigned : U'.Assigned := (lem.family U).1.mpr H.assigned
  obtain ⟨⟨X, _⟩, inj⟩ := lem.bases (labels H.labels)
  -- The labels, chosen before any Jacquet operators.
  obtain ⟨M, Z, cat, temp, marked, ordinary, swaps⟩ :=
    lem.swap lem.comparisons R G paired U' assigned X (coordinates G.degree H.coordinates) F
      H.closed H.component (inj H.full W names) c surj
  let rowLabels : StarRowLabels (L := R) (G := G) (A := F) c :=
    ⟨M, Z, cat, fun x => (temp x).1, fun x => (temp x).2, marked, ordinary⟩
  refine ⟨rowLabels, ?_⟩
  -- Any Jacquet operators on these labels.
  intro E _ _ Q
  obtain ⟨T, hM, hQ, prev⟩ := tableFor Q
  obtain ⟨co, D, hI, hA, hJ, hG, hπ, hb⟩ := swaps T hM
  let perm := inverseDuality U'.J H.onto
  have act : JacquetHead.Action D.dual perm := by
    rw [hJ]
    exact fun _ _ => rfl
  exact ⟨⟨T, hM, hQ, prev, hgood, co, D, hI, hA, hJ, perm, act, hG, hπ, hb⟩⟩

end Langlands.Endoscopy.CoTempered
