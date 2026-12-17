import Langlands.Covering.KazhdanPatterson.KPCentralizerCoordinates
import Langlands.Covering.KazhdanPatterson.KPCentralClassDifference

/-! # Coefficient comparison in strictly lower relative ranks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape scalar)
open Global KPLeviClass Module
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {r n : ℕ} {c : ℤ} {B : BlockShape r}

section Rational
variable {F : Type} [Field F]

theorem KPPrimaryCentralizer.rank_of_scalar {s : GeneralLinear r F}
    (T : KPPrimaryCentralizer s) {z : Fˣ} (hs : s = scalar z) : T.m = r := by
  have hf : Function.Surjective T.embed.toLinearMap := by
    intro g
    apply (T.range_iff g).mpr
    rw [hs, scalar, Matrix.GeneralLinearGroup.coe_scalar]
    exact Matrix.scalar_comm z.val (Commute.all _) g
  have hd := LinearMap.finrank_le_finrank_of_surjective hf
  rw [finrank_matrix, finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin,
    mul_one, mul_assoc, mul_comm T.m (finrank F T.E), T.rank] at hd
  exact le_antisymm T.rank_le (Nat.le_of_mul_le_mul_right hd (T.pos.trans_le T.rank_le))

namespace KPCentralizerCoordinates
variable [CharZero F] {x : B.Levi F} (T : KPCentralizerCoordinates B x)

theorem rank_lt_iff (hr : 0 < r) : (∀ i, (T.block i).m < r) ↔
    finrank F (kpCoefficientAlgebra B x) < r ^ 2 := by
  constructor
  · intro h
    apply kpCoefficientAlgebra_finrank_lt B hr
    rintro ⟨hb,z,hz⟩
    let i : Fin B.length := ⟨0, by omega⟩
    have hsize : B.size i = r := by
      have ht := B.sum_eq
      rw [Finset.sum_eq_single i (fun j _ hji => (hji (Fin.ext (by omega))).elim)
        (by simp)] at ht
      exact ht
    exact (h i).ne (((T.block i).rank_of_scalar (z := z) (congrFun hz i)).trans hsize)
  · intro hd i
    have hsize : B.size i ≤ r :=
      (Finset.single_le_sum (f := B.size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
        B.sum_eq
    rcases eq_or_lt_of_le hsize with hi | hi
    · have he (j : Fin B.length) : j = i := by
        by_contra hj
        have hle : B.size j + B.size i ≤ r := by
          apply le_trans _ B.sum_eq.le
          rw [← Finset.sum_pair hj]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have := B.positive j
        omega
      have hb : B.length = 1 := by
        have h0 := i.isLt
        by_contra h
        have hh := congrArg Fin.val ((he ⟨0, by omega⟩).trans (he ⟨1, by omega⟩).symm)
        exact Nat.zero_ne_one hh
      refine lt_of_lt_of_eq ((T.block i).rank_lt fun hc => ?_) hi
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
      obtain ⟨z,hz⟩ := hc
      have ht := (kpCoefficientAlgebra_top_iff B ((B.positive i).trans_le hsize) x).mpr
        ⟨hb,z,funext fun j => by rw [he j]; exact hz.symm⟩
      change finrank F (kpCoefficientAlgebra B x).toSubmodule < r ^ 2 at hd
      rw [ht, finrank_top, finrank_matrix, finrank_self, Fintype.card_fin, mul_one, ← sq] at hd
      exact lt_irrefl _ hd
    · exact (T.block i).rank_le.trans_lt hi

/-- Replace the unipotent factor with a new tuple in the relative groups. -/
def assemble (u : T.GroupOfPoints) : B.Levi F := kpLeviSemisimple B x * T.inclusion u

theorem assemble_semisimple {u : T.GroupOfPoints} (hu : ∀ i, IsNilpotent ((u i).val - 1)) :
    kpLeviSemisimple B (T.assemble u) = kpLeviSemisimple B x := by
  funext i
  let s := (kpSemisimplePart (x i)).val
  let v := (T.inclusion u i).val
  have hc : Commute s v := congrArg Units.val (congrFun ((T.mem_range _).mp ⟨u,rfl⟩).eq i)
  have hv : IsNilpotent (v - 1) := ((T.block i).nilpotent_iff _).mpr (hu i)
  apply Units.ext
  change matrixSemisimplePart (s * v) = s
  apply matrixSemisimplePart_eq_of_commute ((Commute.refl s).mul_left hc.symm)
    (matrixSemisimplePart_isSemisimple (x i).val)
  simpa only [mul_sub, mul_one] using (hc.sub_right (Commute.one_right _)).isNilpotent_mul_left hv

theorem assemble_orbit {u : T.GroupOfPoints} (hu : ∀ i, IsNilpotent ((u i).val - 1)) :
    unipotentOrbit B (T.assemble u) = T.orbit u := by
  have hv : (fun i => kpUnipotentPart (T.assemble u i)) = T.inclusion u := by
    change (kpLeviSemisimple B (T.assemble u))⁻¹ * T.assemble u = _
    rw [T.assemble_semisimple hu, assemble, inv_mul_cancel_left]
  ext v
  change (∃ a, Commute (kpLeviSemisimple B (T.assemble u)) a ∧
    a * (fun i => kpUnipotentPart (T.assemble u i)) = v * a) ↔ _
  rw [T.assemble_semisimple hu, hv]
  constructor
  · rintro ⟨a,ha,hv'⟩
    obtain ⟨g,rfl⟩ := (T.mem_range a).mpr ha
    refine ⟨g, ?_⟩
    change T.inclusion (g * u * g⁻¹) = v
    rw [map_mul, map_mul, map_inv, hv', mul_inv_cancel_right]
  · rintro ⟨g,rfl⟩
    exact ⟨T.inclusion g, (T.mem_range _).mp ⟨g,rfl⟩, by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]⟩

theorem orbit_ne_one {u : T.GroupOfPoints} (hu : u ≠ 1) : T.orbit u ≠ {1} := by
  intro h
  have hm : T.inclusion u ∈ T.orbit u := ⟨1, by simp⟩
  rw [h, Set.mem_singleton_iff] at hm
  exact hu (T.injective (hm.trans (map_one _).symm))

end KPCentralizerCoordinates
end Rational

namespace KPTraceCoverData.CoefficientDescent
variable {K : Type} [Field K] [NumberField K] [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
  {C : KPTraceCoverData hζ r c} {S : Set (KTheory.NumberFieldPlace K)}
  {a b : KPLeviClass B K → ℂ} (D : C.CoefficientDescent B S a b)

/-- Comparison on all nonidentity unipotent tuples in products whose relative
ranks are strictly below the ambient rank. The cover is the ambient pullback. -/
def RelativeComparison : Prop :=
  ∀ x, CoefficientSupport B S x → ∀ T : KPCentralizerCoordinates B x,
    (∀ i, (T.block i).m < r) → ∀ u : T.GroupOfPoints,
    (∀ i, IsNilpotent ((u i).val - 1)) → u ≠ 1 →
    let H := kpLeviCoefficientCentralizer B x
    D.u H (T.orbit u) = D.v (H.comap (kpNumberFieldAdelicProjection C.datum)) (T.orbit u)

theorem relative_iff_smaller (hr : 0 < r) : D.RelativeComparison ↔ D.SmallerComparison := by
  constructor
  · intro h x hx ho hd
    let T := (hx.primary B S).coordinates
    have hu : T.unipotent ≠ 1 := by
      intro he
      exact ho (by rw [← T.orbit_eq, he, T.orbit_one])
    have hh := h x hx T ((T.rank_lt_iff hr).mpr hd) T.unipotent T.nilpotent hu
    rwa [T.orbit_eq] at hh
  · intro h x hx T ht u hu hn
    have hs := T.assemble_semisimple hu
    have hy : CoefficientSupport B S (T.assemble u) := by
      unfold CoefficientSupport
      rw [hs]
      exact hx
    have hd := (T.rank_lt_iff hr).mp ht
    have hd' : finrank K (kpCoefficientAlgebra B (T.assemble u)) < r ^ 2 := by
      unfold kpCoefficientAlgebra
      rw [hs]
      exact hd
    have he := h _ hy (by rw [T.assemble_orbit hu]; exact T.orbit_ne_one hn) hd'
    have hc : kpLeviCoefficientCentralizer B (T.assemble u) = kpLeviCoefficientCentralizer B x := by
      rw [kpLeviCoefficientCentralizer, kpLeviCoefficientCentralizer, hs]
    rwa [hc, T.assemble_orbit hu] at he

/-- In ranks at most two a strictly smaller centralizer cannot contribute
any nonidentity unipotent orbit on the coefficient support. -/
theorem smallerComparison_of_le_two (hr : r ≤ 2) : D.SmallerComparison := by
  intro x hx ho hd
  let T := (hx.primary B S).coordinates
  obtain ⟨i, hi, _⟩ := T.exists_rank_gt_one ho
  have hp := hi.trans_le ((T.block i).rank_le.trans
    ((Finset.single_le_sum (f := B.size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      B.sum_eq))
  have := (T.rank_lt_iff (by omega)).mpr hd i
  omega

end KPTraceCoverData.CoefficientDescent
end Langlands.KazhdanPatterson
