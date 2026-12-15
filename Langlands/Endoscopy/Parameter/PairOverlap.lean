import Langlands.Endoscopy.Parameter.ConstituentDuality

/-! # The extra conjugate-dual pairs across a splitting -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open scoped Classical
namespace DualPairs
open Multiset
variable {α : Type*} (D : α → α) (M N : Multiset α)

theorem mem_residual (a : α) : a ∈ residual D M ↔ D a = a ∧ M.count a % 2 = 1 := by
  simp only [residual, Finset.mem_filter, mem_toFinset, ← count_pos]
  exact and_iff_right_of_imp fun h => by omega

theorem residual_add : residual D (M + N) =
    (residual D M ∪ residual D N) \ (residual D M ∩ residual D N) := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, mem_residual, count_add]
  by_cases h : D a = a
  · simp only [h, true_and]; omega
  · simp [h]

theorem card_eq_pairs (hD : Function.Involutive D) (hM : M.map D = M) :
    M.card = 2 * pairCount D M + (residual D M).card := by
  obtain ⟨L,S,h⟩ := exists_labeling D M hD hM
  have hr : (residual D M).card = S.card := congrArg Multiset.card (h.residual_eq hD)
  rw [h.pairCount_eq hD, hr, h.1, card_add, card_add, card_map, two_mul]

/-- The pairs gained on combining two stable multisets correspond in number to
fixed points occurring with odd multiplicity on both sides. -/
theorem pairCount_union (hD : Function.Involutive D) (hM : M.map D = M) (hN : N.map D = N) :
    pairCount D (M + N) = pairCount D M + pairCount D N + (residual D M ∩ residual D N).card := by
  have hm := card_eq_pairs D M hD hM
  have hn := card_eq_pairs D N hD hN
  have h := card_eq_pairs D (M + N) hD (by rw [map_add, hM, hN])
  rw [card_add, residual_add] at h
  have hu := Finset.card_union_add_card_inter (residual D M) (residual D N)
  have hs : residual D M ∩ residual D N ⊆ residual D M ∪ residual D N :=
    fun _ ha => Finset.mem_union.mpr (.inl (Finset.mem_inter.mp ha).1)
  have he := Finset.card_sdiff_add_card_eq_card hs
  omega

end DualPairs

namespace QuadraticWeilLift
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne DualPairs
universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n t : ℕ}
    (s : QuadraticWeilLift F E) {d : Fin t → ℕ}
    (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))
    (e : Fin m ⊕ Fin n ≃ Fin t)

/-- The common unpaired classes of the two parts of a family. -/
def pairOverlap : Finset (Langlands.VirtualRepresentation.Weil.IrreducibleBasis.{u,0}
    (weilSubgroup F E)) :=
  residual s.conjugateDual (∑ i, infinitesimalClasses (Y (e (.inl i)))) ∩
  residual s.conjugateDual (∑ i, infinitesimalClasses (Y (e (.inr i))))

theorem infinitesimalPairs_split {a : ℂ}
    (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) :
    s.infinitesimalPairs Y =
      s.infinitesimalPairs (d := fun i => d (e (.inl i))) (fun i => Y (e (.inl i))) +
      s.infinitesimalPairs (d := fun i => d (e (.inr i))) (fun i => Y (e (.inr i))) +
      (s.pairOverlap Y e).card := by
  have stable {k : ℕ} (f : Fin k → Fin t) :
      (∑ i, infinitesimalClasses (Y (f i))).map s.conjugateDual =
        ∑ i, infinitesimalClasses (Y (f i)) := by
    change Multiset.mapAddMonoidHom s.conjugateDual (∑ i, infinitesimalClasses (Y (f i))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨A,hA,_,B,h,_⟩ := hp (f i)
    rw [← hA]
    exact s.infinitesimalClasses_stable A h
  unfold infinitesimalPairs
  rw [← Equiv.sum_comp e (fun i => infinitesimalClasses (Y i)), Fintype.sum_sum_type]
  unfold pairOverlap
  rw [pairCount_union _ _ _ s.conjugateDual_involutive (stable fun i => e (.inl i))
    (stable fun i => e (.inr i))]
  congr 2
  ext b
  simp only [Finset.mem_inter]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
