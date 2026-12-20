import Langlands.Endoscopy.CoTempered.TableSpectrum
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.Classification.LocalAubert

/-! # Tempered occurrences and the corrected pairing on a packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe u g r i o w t v k h

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}

/-- Coordinates on an assigned Aubert row. The equivalence is on occurrences of
blocks and the quotient isomorphism is required to preserve their generators. -/
structure JacquetSwap (R : StarCaseRealization X T) (L : TableLabels B W) where
  I : InfinitesimalData.{t,v,k,h} B.C
  row : B.AubertRow I p.residual
  dual : B.Duality
  assigned : row.Assigned dual
  good : (B.P row.swap.original).bad = 0
  index : (B.P p.residual).I ≃ (B.P row.swap.original).I
  label : ∀ j, L.label row.swap.original (index j) =
    (R.label j, B.C.arthurDim ((B.P p.residual).block j))
  generator : ∀ j, row.swap.quotient ((B.P p.residual).family.centralRelations.mkQ (e j)) =
    (B.P row.swap.original).family.centralRelations.mkQ (e (index j))
  basis : W ↪ I.Class
  fixed : ∀ j, I.dual (basis (R.label j)) = basis (R.label j)
  middle : ∀ j, ¬Even (B.C.arthurDim ((B.P p.residual).block j)) →
    (row.weights j).middle = {basis (R.label j)}

namespace JacquetSwap
variable {R : StarCaseRealization X T} {L : TableLabels B W} (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} R L)

/-- The tempered occurrence corresponding to the inducing member under the assignment. -/
abbrev occ : TableOcc B :=
  ⟨D.row.swap.original,D.row.swap.tempered,D.good,D.assigned.choose.symm T.inducingOcc⟩

theorem param : TableOcc.param L D.occ = X.φ₀ := by
  rw [R.blocks, ofFamily]
  change (Finset.univ.val.map (L.label D.row.swap.original)) = _
  rw [← Multiset.map_univ_val_equiv D.index, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => D.label j

private theorem overlap (par : ∀ b n m, (b,n) ∈ X.φ₀ → (b,m) ∈ X.φ₀ → n % 2 = m % 2)
    (j : (B.P p.residual).I) :
    (B.P p.residual).family.overlapCharacter D.I.dual (fun j => (D.row.weights j).classes)
      D.row.iso ((B.P p.residual).family.centralRelations.mkQ (e j)) =
    correction X.φ₀ (R.label j) (B.C.arthurDim ((B.P p.residual).block j)) := by
  let a := fun z => B.C.arthurDim ((B.P p.residual).block z)
  have mem (z) : (R.label z, a z) ∈ X.φ₀ := by
    rw [R.blocks, ofFamily]
    exact Multiset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have hp (z z') (he : D.basis (R.label z) = D.basis (R.label z')) : Even (a z) ↔ Even (a z') := by
    rw [Nat.even_iff, Nat.even_iff, par _ _ _ (mem z) (by rw [D.basis.injective he]; exact mem z')]
  rw [overlapCharacter_eq_correction D.row.weights _ D.row.iso D.I.invol
    (fun z => D.basis (R.label z)) D.fixed D.middle hp j, R.blocks,
    correction_ofFamily, correction_ofFamily]
  simp only [D.basis.injective.eq_iff]

private theorem value (par : ∀ b n m, (b,n) ∈ X.φ₀ → (b,m) ∈ X.φ₀ → n % 2 = m % 2)
    (j : (B.P p.residual).I) :
    X.p₀ (R.label j) (B.C.arthurDim ((B.P p.residual).block j)) =
      correction X.φ₀ (R.label j) (B.C.arthurDim ((B.P p.residual).block j)) *
        B.sign D.row.swap.original D.occ.occ (e (D.index j)) := by
  let z := (B.P p.residual).family.centralRelations.mkQ (e j)
  have h := D.assigned.choose_spec.2 (D.assigned.choose.symm T.inducingOcc) z
  rw [Equiv.apply_symm_apply] at h
  refine (R.values j).trans (h.trans ?_)
  exact congrArg₂ (fun u v : ℂ => u * v) (D.overlap par j)
    (congrArg (fun u => (B.packet D.row.swap.original).pairing D.occ.occ u) (D.generator j))

/-- The computation applies to the particular preimage chosen by `TableOcc.gen`,
so no distinctness assumption on the block labels is needed. -/
theorem values (par : ∀ b n m, (b,n) ∈ X.φ₀ → (b,m) ∈ X.φ₀ → n % 2 = m % 2)
    (b : W) (n : ℕ) (hm : (b,n) ∈ X.φ₀) :
    X.p₀ b n = correction X.φ₀ b n * TableOcc.gen L D.occ b n := by
  have hex := (TableOcc.mem_param L (z := D.occ)).mp (D.param.symm ▸ hm)
  rw [TableOcc.gen, dite_eq_left hex]
  obtain ⟨j,hj⟩ := D.index.surjective hex.choose
  have he := D.label j
  rw [hj, hex.choose_spec] at he
  have h := D.value par j
  rw [← (Prod.mk.inj he).1, ← (Prod.mk.inj he).2, hj] at h
  exact h

end JacquetSwap

/-- Each table generator has order dividing two, also at short lengths. -/
theorem TableOcc.gen_sq (L : TableLabels B W) (σ : TableOcc B) (b : W) (n : ℕ) :
    TableOcc.gen L σ b n ^ 2 = 1 := by
  unfold TableOcc.gen
  split
  · rename_i h
    have he : e h.choose + e h.choose = 0 := funext fun z => CharTwo.add_self_eq_zero (e h.choose z)
    rw [PacketTable.sign, sq, ← AddChar.map_add_eq_mul, ← _root_.map_add, he,
      _root_.map_zero, AddChar.map_zero_eq_one]
  · exact one_pow _

end Langlands.Endoscopy.CoTempered
