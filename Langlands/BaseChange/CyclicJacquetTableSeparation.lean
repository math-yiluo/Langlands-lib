import Langlands.BaseChange.CyclicJacquetTablePrefix
import Langlands.BaseChange.CyclicSteinbergJacquetModel

/-! # The central character of the equal-row Jacquet grade -/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open Langlands.Classification Unramified

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (C : BlockShape (m + 1))

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "J" => Rep.of ((T).normalizedJacquet C
  (CyclicSteinbergColumnTrace.inducedSteinberg.{u, v} F h ζ))

private theorem blockExponents_eq_of_norms_eq (a b : Tables C (rowShape h))
    (hnorm : ∀ t : Fin C.length → F.Carrierˣ,
      (∏ i, (T).normalizedAbs (t i : F.Carrier) ^ tableBlockCentralExponent h a i) =
        ∏ i, (T).normalizedAbs (t i : F.Carrier) ^ tableBlockCentralExponent h b i)
    (i : Fin C.length) : tableBlockCentralExponent h a i = tableBlockCentralExponent h b i := by
  let t (j : Fin C.length) := if j = i then (T).uniformizerUnit else 1
  have hprod (c : Tables C (rowShape h)) :
      (∏ j, (T).normalizedAbs (t j : F.Carrier) ^ tableBlockCentralExponent h c j) =
        (T).normalizedAbs (T).uniformizer ^ tableBlockCentralExponent h c i := by
    rw [Finset.prod_eq_single i]
    · simp [t]
    · intro j _ hji
      simp [t, hji, (T).normalizedAbs_one]
    · simp
  have hval0 : 0 < (T).normalizedAbs (T).uniformizer :=
    (T).normalizedAbs_pos (T).uniformizerUnit.ne_zero
  have hval1 : (T).normalizedAbs (T).uniformizer < 1 := by
    rw [(T).normalizedAbs_uniformizer, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (T).residueCardinality_gt_one)
  have he := hnorm t
  rw [hprod a, hprod b] at he
  exact (Real.rpow_right_inj hval0 hval1.ne).mp he

/-- In the actual normalized Jacquet filtration, the equal-row grade has a
scalar central character distinct from that of each other grade. -/
def CyclicJacquetTableSeparationStatement : Prop :=
  ‖(ζ : ℂ)‖ = 1 → ∀ hdiv : ∀ i, r ∣ C.size i,
  ∃ (k : ℕ) (e : Fin k ≃ MinimalRepresentatives (rowShape h) C)
    (s : ObjectRepFiltration J k) (j₀ : Fin k)
    (χ : Fin k → Subgroup.center (C.Levi F.Carrier) →* ℂˣ),
    tablesEquiv (rowShape h) C (e j₀) = cyclicJacquetBalancedTable h C hdiv ∧
    (∀ j, Nonempty ((s.gradedRepresentation j).ρ.Equiv
      (steinbergTableRepresentation.{u, v} F h ζ (e j)))) ∧
    (∀ j, HasScalarCharacter (s.gradedRepresentation j).ρ
      (Subgroup.center (C.Levi F.Carrier)).subtype (χ j)) ∧
    (∀ j, j ≠ j₀ → χ j ≠ χ j₀)

set_option maxHeartbeats 4000000 in
theorem cyclicJacquetTableSeparation : CyclicJacquetTableSeparationStatement.{u, v} F h ζ C := by
  classical
  intro hζ hdiv
  obtain ⟨k, e, s, hgrade⟩ := cyclicSteinbergJacquetModel.{u, v} p F h ζ C
  let eb := e.trans (tablesEquiv (rowShape h) C)
  let j₀ := eb.symm (cyclicJacquetBalancedTable h C hdiv)
  have hb : tablesEquiv (rowShape h) C (e j₀) = cyclicJacquetBalancedTable h C hdiv :=
    eb.apply_symm_apply _
  choose χ hscalar hnorm using
    (fun j => cyclicJacquetTableCentral.{u, v} h F ζ (e j) hζ)
  refine ⟨k, e, s, j₀, χ, hb, hgrade, ?_, ?_⟩
  · intro j z v
    let q := (hgrade j).some
    apply q.toLinearEquiv.injective
    calc
      _ = (steinbergTableRepresentation.{u, v} F h ζ (e j)) (z : C.Levi F.Carrier) (q v) :=
        Representation.IntertwiningMap.isIntertwining _ _ q.toIntertwiningMap (z : C.Levi F.Carrier) v
      _ = (χ j z : ℂ) • q v := hscalar j z (q v)
      _ = _ := (q.toLinearEquiv.map_smul (χ j z : ℂ) v).symm
  · intro j hj hχ
    apply hj
    apply eb.injective
    change tablesEquiv (rowShape h) C (e j) = tablesEquiv (rowShape h) C (e j₀)
    rw [hb]
    apply cyclicJacquetTablePrefix h hdiv
    apply blockExponents_eq_of_norms_eq F h C
    intro t
    rw [← hb, ← hnorm j t, ← hnorm j₀ t, hχ]

end Langlands.BaseChange.CyclicJacquetTableRefinement
