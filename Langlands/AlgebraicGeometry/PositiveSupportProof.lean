import Langlands.AlgebraicGeometry.PositiveSupport
import Langlands.AlgebraicGeometry.MovingPointIncidenceProof

/-! # Covering the total weight locus by ordered partitions -/

open AlgebraicGeometry CategoryTheory Order
open scoped ENat

universe u v

namespace Langlands.AlgebraicGeometry

/-- Enumerating the support gives an ordered partition with the same total. -/
private theorem enumerateSupport {α : Type*} (w : α → ℕ) {d : ℕ} (s : Finset α)
    (hs : ∀ y, y ∈ s ↔ 0 < w y) (hd : ∑ y ∈ s, w y = d) :
    ∃ (c : Composition d) (x : Fin c.length → α), Function.Injective x ∧
      (∀ i, w (x i) = c.blocksFun i) ∧ (∀ y, 0 < w y → y ∈ Set.range x) := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → ℕ := fun i => w (e i)
  have hpos : ∀ {k}, k ∈ List.ofFn f → 0 < k := by
    intro k hk
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    exact (hs _).mp (e i).property
  have hsum : (List.ofFn f).sum = d := by
    rw [List.sum_ofFn]
    exact (e.sum_comp (fun y => w y)).trans ((Finset.sum_coe_sort s w).trans hd)
  let c : Composition d := ⟨List.ofFn f, hpos, hsum⟩
  have hlen : c.length = s.card := List.length_ofFn
  let e' : Fin c.length ≃ s := (finCongr hlen).trans e
  refine ⟨c, fun i => (e' i).val, Subtype.val_injective.comp e'.injective,
    fun i => (List.get_ofFn f i).symm, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := e'.surjective ⟨y, (hs y).mpr hy⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Each ordered partition records the entire positive support at a single lift. -/
theorem totalWeightLocus_eq_iUnion {B : Scheme.{u}} {X A : Over B}
    (w : GeometricWeight X A) (d : ℕ) :
    totalWeightLocus w d = ⋃ c : Composition d, partitionLocus w c := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨Ω, F, hΩ, b, hb, s, hs, hd⟩
    obtain ⟨c, hx⟩ := enumerateSupport (w Ω b) s hs hd
    exact ⟨c, Ω, F, hΩ, b, hb, hx⟩
  · rintro ⟨c, Ω, F, hΩ, b, hb, x, hx, hw, hcover⟩
    refine ⟨Ω, F, hΩ, b, hb, Finset.univ.map ⟨x, hx⟩, ?_, ?_⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
        exact (hw i).symm ▸ c.one_le_blocksFun i
      · intro hy
        obtain ⟨i, rfl⟩ := hcover y hy
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · rw [Finset.sum_map]
      exact (Finset.sum_congr rfl (fun i _ => hw i)).trans c.sum_blocksFun

/-- The finite cover and the codimension bound for a fixed total weight. -/
theorem positiveSupport : PositiveSupportStatement.{u, v} := by
  intro B X A _ _ w d
  refine ⟨totalWeightLocus_eq_iUnion w d, ?_⟩
  intro heval
  have hpiece (c : Composition d) : (d : ℕ∞) ≤ schemeCodim (partitionLocus w c) := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    refine le_iInf₂ fun p hp => ?_
    obtain ⟨Ω, F, hΩ, b, rfl, x, hx, hw, _⟩ := hp
    have bounds (i : Fin c.length) : 0 < w Ω b (x i) ∧ w Ω b (x i) ≤ d := by
      rw [hw i]
      exact ⟨c.one_le_blocksFun i, c.blocksFun_le i⟩
    have h := movingPointIncidence.{u, v} B X.left A.left X.hom A.hom Ω b c.length
      (fun i => (x i).left)
      (fun i => w Ω b (x i)) (fun _ _ hij => hx (Over.OverMorphism.ext hij))
      (fun i => Over.w (x i))
      (heval Ω b c.length x (c.length_pos_iff.mpr hd) c.length_le hx bounds)
    simpa only [hw, c.sum_blocksFun] using h
  refine ⟨hpiece, ?_⟩
  rw [totalWeightLocus_eq_iUnion]
  refine le_iInf₂ fun p hp => ?_
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hp
  exact (hpiece c).trans (iInf₂_le p hc)

end Langlands.AlgebraicGeometry
