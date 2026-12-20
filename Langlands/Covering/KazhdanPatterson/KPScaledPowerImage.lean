import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPEllipticTraceCharacter
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.BaseChange.FiniteAlgebraUnits

/-! # Power images of small scaled Iwahori radicals -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open GeneralLinear AffineGeneric Filter _root_.Topology
open scoped Classical
namespace EllipticTrace
open private radical_nhds radical_compact small_smul scaledDifference from
  Langlands.Covering.KazhdanPatterson.KPEllipticTraceCharacter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
local notation "G" => GeneralLinear (m+1) F
local notation "Mat₀" => Matrix (Fin (m+1)) (Fin (m+1)) F
local notation "R" => {X : Mat₀ | IsIwahoriRadical X}

theorem small_scaled {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ t : F in 𝓝 0, t ≠ 0 → ∀ x : G, scaledDifference t x ∈ R → x ∈ U := by
  rw [(BaseChange.isEmbedding_generalLinear_val (E := F) (m+1)).isInducing.nhds_eq_comap] at hU
  obtain ⟨V,hV,hVU⟩ := Filter.mem_comap.mp hU
  have hV' : {X : Mat₀ | 1+X ∈ V} ∈ 𝓝 (0 : Mat₀) :=
    (continuous_const.add continuous_id).continuousAt (by simpa using hV)
  filter_upwards [small_smul hV'] with t ht ht' x hx
  apply hVU
  have h : 1 + t • scaledDifference t x ∈ V := ht _ hx
  simpa [scaledDifference,smul_inv_smul₀ ht'] using h

private theorem small_multiplier (η : Mat₀ → ℂ) (hη : IsLocallyConstant η) :
    ∀ᶠ u : G in 𝓝 1, ∀ X ∈ R, X * u.val ∈ R ∧ η (X * u.val) = η X := by
  let P := {p : G × Mat₀ | p.2 * p.1.val ∈ R ∧ η (p.2 * p.1.val) = η p.2}
  have hp : P ∈ 𝓝 (1 : G) ×ˢ 𝓝ˢ R := by
    apply radical_compact.mem_prod_nhdsSet_of_forall
    intro X hX
    rw [← nhds_prod_eq]
    have hr : R ∈ 𝓝 X := by
      have ht : {Y : Mat₀ | Y-X ∈ R} ∈ 𝓝 X :=
        (continuous_id.sub continuous_const).continuousAt (by simpa using (radical_nhds (F := F) (m := m)))
      exact mem_of_superset ht fun Y hY => by
        simpa using (show IsIwahoriRadical (Y-X) from hY).add hX
    have hc : Continuous (fun p : G × Mat₀ => p.2 * p.1.val) := by fun_prop
    have ht : Tendsto (fun p : G × Mat₀ => p.2 * p.1.val) (𝓝 (1,X)) (𝓝 X) := by
      simpa using hc.tendsto (1,X)
    change ∀ᶠ p : G × Mat₀ in 𝓝 (1,X), p.2 * p.1.val ∈ R ∧ η (p.2 * p.1.val) = η p.2
    filter_upwards [ht hr, ht.eventually (hη.eventually_eq X),
      (continuous_snd.tendsto ((1 : G),X)).eventually (hη.eventually_eq X)] with p hp he he'
    exact ⟨hp,he.trans he'.symm⟩
  obtain ⟨V,hV,A,hA,hs⟩ := mem_prod_iff.mp hp
  exact Filter.eventually_of_mem hV fun t ht X hX => hs (Set.mk_mem_prod ht (subset_of_mem_nhdsSet hA hX))

private theorem coord_power (n : ℕ) (hn : (n : F) ≠ 0) (η : Mat₀ → ℂ) (hη : IsLocallyConstant η) :
    ∀ᶠ x : G in 𝓝 1, ∀ t : F,
      (scaledDifference t x ∈ R ↔ scaledDifference ((n : F)*t) (x^n) ∈ R) ∧
      (scaledDifference t x ∈ R → η (scaledDifference ((n : F)*t) (x^n)) = η (scaledDifference t x)) := by
  let B := fun x : G => (n : F)⁻¹ • ∑ i ∈ Finset.range n, x.val ^ i
  have hB : Continuous B := by unfold B; fun_prop
  have h1 : B 1 = 1 := by
    simp only [B,Units.val_one,one_pow,Finset.sum_const,Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul F n, inv_smul_smul₀ hn]
  let T := {u : G | ∀ X ∈ R, X * u.val ∈ R ∧ η (X * u.val) = η X}
  have hT : T ∈ 𝓝 (1 : G) := small_multiplier η hη
  have hi : (fun u : G => u⁻¹) ⁻¹' T ∈ 𝓝 1 := continuous_inv.continuousAt (by simpa using hT)
  have : IsModuleTopology F Mat₀ := inferInstanceAs (IsModuleTopology F (Fin (m+1) → Fin (m+1) → F))
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat₀)
  have hU := hv.isOpenMap.image_mem_nhds (inter_mem hT hi)
  have hlim := hB.tendsto 1
  rw [h1] at hlim
  filter_upwards [hlim hU] with x hx t
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := hx
  have heq : scaledDifference ((n : F)*t) (x^n) = scaledDifference t x * u.val := by
    rw [he,scaledDifference,scaledDifference,Units.val_pow_eq_pow_val]
    unfold B
    rw [smul_mul_assoc,mul_smul_comm,mul_geom_sum,mul_inv_rev, mul_smul]
  rw [heq]
  refine ⟨⟨fun h => (hu _ h).1, fun h => ?_⟩,fun h => (hu _ h).2⟩
  have h' := (show u⁻¹ ∈ T from hu') _ h
  simpa only [mul_assoc,Units.mul_inv,mul_one,Set.mem_ofPred_eq] using h'.1

end EllipticTrace
open EllipticTrace AffineGeneric

/-- On sufficiently small scaled radicals the power map changes the scale by `n`
and preserves a given locally constant function in the scaled coordinates. -/
def KPScaledPowerImageStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m n : ℕ), (n : F) ≠ 0 → ∀ η : Matrix (Fin (m+1)) (Fin (m+1)) F → ℂ, IsLocallyConstant η →
    ∀ᶠ t : F in 𝓝 0, t ≠ 0 →
      let J := fun a : F => {x : GeneralLinear (m+1) F | IsIwahoriRadical (a⁻¹ • (x.val - 1))}
      (fun x => x ^ n) '' J t = J ((n : F)*t) ∧
      ∀ x ∈ J t, η (((n : F)*t)⁻¹ • ((x^n).val - 1)) = η (t⁻¹ • (x.val - 1))

theorem kpScaledPowerImage : KPScaledPowerImageStatement := by
  intro F _ _ _ _ m n hn η hη
  let G := GeneralLinear (m+1) F
  obtain ⟨U,hU,hP⟩ := (coord_power n hn η hη).exists_mem
  have hopen : (fun x : G => x^n) '' U ∈ 𝓝 (1 : G) := by
    rw [← show Filter.map (fun x : G => x ^ n) (𝓝 1) = 𝓝 1 from
      localFieldPowerMapOpenAtOne_generalLinear n hn (m+1),Filter.mem_map]
    exact mem_of_superset hU (Set.subset_preimage_image _ _)
  have ht : Tendsto (fun t : F => (n : F)*t) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : F => (n : F)*t) := by fun_prop
    simpa only [mul_zero] using hc.tendsto 0
  filter_upwards [small_scaled hU,ht.eventually (small_scaled hopen)] with t hu hv hne
  refine ⟨Set.Subset.antisymm ?_ ?_,fun x hx => (hP x (hu hne x hx) t).2 hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hP x (hu hne x hx) t).1.mp hx
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hv (mul_ne_zero hn hne) y hy
    exact ⟨x,(hP x hx t).1.mpr hy,rfl⟩

#check KPScaledPowerImageStatement
end Langlands.KazhdanPatterson
