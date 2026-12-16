import Langlands.Endoscopy.ECR.WeilAubert
import Langlands.Endoscopy.Parameter.BaseSupport
import Langlands.Endoscopy.Packet.WeilGenerator

/-! # The generator formula with full first-factor multiplicities -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter Packet
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {P : Parameter.{u,v,w,i} C} {S : Spectrum.{u,v,w,g,r} C}

namespace WeilCatalog
variable (R : WeilCatalog C s)

/-- Combine the first-factor supports, retaining repetitions between blocks. -/
def bases (L : Multiset C.Block) : Multiset (IrreducibleBasis.{l,0} (weilSubgroup F E)) :=
  L.bind fun b => baseSupport (R.realize b)

/-- Multiplicity across all lengths, including both members of every dual pair. -/
def multiplicity (L : Multiset C.Block) (ρ : IrreducibleBasis.{l,0} (weilSubgroup F E)) : ℕ :=
  (R.bases L).count ρ

end WeilCatalog

namespace WeilDecomposition
variable (D : WeilDecomposition R P)

theorem bases_good : R.bases (Finset.univ.val.map P.block) =
    Finset.univ.val.map fun j => (D.good j).base := by
  rw [WeilCatalog.bases, Multiset.bind_map]
  refine (Multiset.bind_congr (g := fun j => {(D.good j).base}) ?_).trans (Multiset.bind_singleton _ _)
  intro j _
  rw [D.realizes]
  exact (D.good j).baseSupport_eq

include D in
theorem bases_paired : R.bases (P.bad.map C.dualConj) = (R.bases P.bad).map s.conjugateDual := by
  rw [WeilCatalog.bases, WeilCatalog.bases, Multiset.bind_map, Multiset.map_bind]
  apply Multiset.bind_congr
  intro b hb
  obtain ⟨_,_,_,X,Y,hX,hY,⟨e⟩⟩ := D.paired b hb
  let f (A : SizedArthur F E) := baseSupport A.2
  change f ⟨_,R.realize (C.dualConj b)⟩ = (f ⟨_,R.realize b⟩).map s.conjugateDual
  rw [hX, hY]
  simp only [f, X.baseSupport_eq, Y.baseSupport_eq, Multiset.map_singleton, X.base_dual s Y e]

theorem bases_blocks : R.bases P.blocks = R.bases P.bad +
    (Finset.univ.val.map fun j => (D.good j).base) + (R.bases P.bad).map s.conjugateDual := by
  rw [← D.bases_good, ← D.bases_paired]
  simp only [WeilCatalog.bases, Parameter.blocks, Catalog.expand, Multiset.add_bind]

theorem multiplicity_fixed (ρ : IrreducibleBasis.{l,0} (weilSubgroup F E)) (hρ : s.conjugateDual ρ = ρ) :
    R.multiplicity P.blocks ρ = (blockFiber (fun j => (D.good j).base) ρ).card +
      2 * R.multiplicity P.bad ρ := by
  have he : ((R.bases P.bad).map s.conjugateDual).count ρ = (R.bases P.bad).count ρ := by
    simpa only [hρ] using Multiset.count_map_eq_count' s.conjugateDual (R.bases P.bad)
      s.conjugateDual_involutive.injective ρ
  unfold WeilCatalog.multiplicity
  rw [D.bases_blocks, Multiset.count_add, Multiset.count_add, he, Multiset.count_map,
    add_comm ((R.bases P.bad).count _), add_assoc, ← two_mul]
  simp only [blockFiber, Finset.card, Finset.filter_val, eq_comm (a := ρ)]

end WeilDecomposition

namespace WeilAubert
variable (B : WeilAubert R S P)

theorem generator_full (j : P.I) (he : ¬Even (C.arthurDim (P.block j)) →
    Even ((blockFiber (fun k => (B.blocks.good k).base) (B.blocks.good j).base).filter
      fun k => Even (C.arthurDim (P.block k))).card) :
    B.data.correction (e j) = if Even (C.arthurDim (P.block j)) then 1 else
      -(-1 : ℂ) ^ R.multiplicity P.blocks (B.blocks.good j).base := by
  change parityCharacter (overlapParity s.conjugateDual (fun k => (B.blocks.weights k).classes) (e j)) = _
  split_ifs with hj
  · rw [overlapParity_e, WeightString.overlapWeight_even _ _ s.conjugateDual_involutive hj,
      AddChar.map_zero_eq_one]
  · have hm (k : P.I) : ¬Even (C.arthurDim (P.block k)) →
        (B.blocks.weights k).middle = {(B.blocks.good k).base} :=
      s.weilWeightString_middle _ (B.blocks.fixed k) _
    rw [overlapParity_odd_sign _ s.conjugateDual_involutive j _ (B.blocks.fixed j) (hm j hj),
      middleMultiplicity_sign _ _ hm _ (he hj), B.blocks.multiplicity_fixed _ (B.blocks.fixed j),
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem pairing_generator (j : P.I) (z : B.old.Occ)
    (hpar : ∀ k, (B.blocks.good k).base = (B.blocks.good j).base →
      (Even (C.arthurDim (P.block k)) ↔ Even (C.arthurDim (P.block j)))) :
    B.data.packet.pairing z (P.family.centralRelations.mkQ (e j)) =
      (if Even (C.arthurDim (P.block j)) then 1 else
        -(-1 : ℂ) ^ R.multiplicity P.blocks (B.blocks.good j).base) *
          B.old.pairing z (P.family.centralRelations.mkQ (e j)) := by
  change B.data.correction (e j) * _ = _
  rw [B.generator_full j]
  · rfl
  intro hj
  have hz : ∀ t : Finset P.I, (∀ k ∈ t, ¬Even (C.arthurDim (P.block k))) →
      Even (t.filter fun k => Even (C.arthurDim (P.block k))).card := by
    intro t ht
    rw [Finset.filter_eq_empty_iff.mpr ht, Finset.card_empty]
    exact Even.zero
  apply hz
  intro k hk h
  have mem {α : Type (max l 1)} (f : P.I → α) (a : α) (h : k ∈ blockFiber f a) : f k = a :=
    (Finset.mem_filter.mp h).2
  exact hj ((hpar k (mem _ _ hk)).mp h)

end WeilAubert
end Langlands.Endoscopy.ECR
