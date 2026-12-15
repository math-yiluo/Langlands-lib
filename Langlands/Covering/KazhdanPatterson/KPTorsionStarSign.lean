import Langlands.Covering.KazhdanPatterson.KPSmallStarSign
import Langlands.Covering.KazhdanPatterson.KPPowerOrbitalGerm
import Langlands.BushnellKutzko.PureStratumTopNonsplitProof

/-! # Limiting quadratic signs near split torsion elements -/

noncomputable section
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant BlockShape)
open BaseChange LocalClassField JacquetLanglands Filter _root_.Polynomial _root_.Topology
open HarmonicAnalysis UnitConjugation
open private exists_distinct_scalars mem_levi_of_distinct from
  Langlands.Covering.KazhdanPatterson.KPSplitTorsionLevi

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}

private theorem small_block (z : Fˣ) (hz : z ^ n = 1) (he : Even n) (r : ℕ) :
    ∀ᶠ u in 𝓝 (1 : GeneralLinear r F),
      ∃ a : Fˣ, determinant (scalar z * u) = determinant (scalar z : GeneralLinear r F) * a ^ 2 ∧
      (IsRegularSemisimple ((scalar z * u) ^ n) →
        kpStarSign (scalar z * u) = hilbertSymbol F z ((-1) ^ Fintype.card (KPIndexPair r))) := by
  have hs : ∀ᶠ g in 𝓝 (1 : GeneralLinear r F), ∃ x : GeneralLinear r F, g = x ^ 2 := by
    rw [← show Filter.map (fun x : GeneralLinear r F => x ^ 2) (𝓝 1) = 𝓝 1 from
      localFieldPowerMapOpenAtOne_generalLinear 2 (by norm_num : (2 : ℕ) ≠ (0 : F)) r,
      eventually_map]
    exact Eventually.of_forall fun x => ⟨x,rfl⟩
  filter_upwards [kpSmallStarSign F r, hs] with u hu hx
  obtain ⟨a,ha⟩ := hx
  have hd : determinant u = determinant a ^ 2 := by rw [ha,map_pow]
  refine ⟨determinant a, by rw [map_mul,hd], fun hr => ?_⟩
  have hc : Commute (scalar z) u := by
    exact Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [hc.mul_pow, ← map_pow, hz, map_one, one_mul] at hr
  have hl := kpStarSignScalarLaw_of_regular_pow u he hr z
  unfold KPStarSignScalarLaw at hl
  rw [hl, hu (kpRegular_of_regular_pow hr), one_mul, hd, ← zpow_natCast (determinant a) 2,
    ← zpow_mul, mul_comm (↑(2 : ℕ) : ℤ), zpow_mul, zpow_natCast, hilbertSymbol_mul_sq_right]

private theorem small_levi (B : BlockShape r) (z : Fin B.length → Fˣ)
    (hz : ∀ i, z i ^ n = 1) (he : Even n) :
    ∃ c : ℤˣ, ∀ᶠ u in 𝓝 (1 : GeneralLinear r F), ∀ d : B.Levi F, B.leviEmbedding F d = u →
      IsRegularSemisimple ((B.blockScalar F z * u) ^ n) → kpStarSign (B.blockScalar F z * u) = c := by
  let t := B.blockScalarLevi F z
  let b := ∏ i, hilbertSymbol F (z i) ((-1) ^ Fintype.card (KPIndexPair (B.size i)))
  let a := ∏ p : KPIndexPair B.length,
    hilbertSymbol F (determinant (t p.1.1)) (determinant (t p.1.2))
  have hi : IsEmbedding (B.leviEmbedding F) :=
    IsEmbedding.subtypeVal.comp (B.leviEquivContinuous F).toHomeomorph.isEmbedding
  refine ⟨b * a, ?_⟩
  have h : ∀ᶠ d in 𝓝 (1 : B.Levi F), IsRegularSemisimple (B.leviEmbedding F (t * d) ^ n) →
      kpStarSign (B.leviEmbedding F (t * d)) = b * a := by
    have H := Filter.eventually_all.mpr fun i =>
      ((continuous_apply i : Continuous fun d : B.Levi F => d i).tendsto 1).eventually
        (small_block (z i) (hz i) he (B.size i))
    filter_upwards [H] with d hd hr
    rw [kpStarSign_leviEmbedding B _ he hr]
    rw [← map_pow] at hr
    congr 1
    · exact Finset.prod_congr rfl fun i _ => (hd i).choose_spec.2 (isRegularSemisimple_block B hr i)
    · apply Finset.prod_congr rfl
      intro p _
      change hilbertSymbol F (determinant (scalar (z p.1.1) * d p.1.1))
        (determinant (scalar (z p.1.2) * d p.1.2)) = _
      rw [(hd p.1.1).choose_spec.1, (hd p.1.2).choose_spec.1, hilbertSymbol_mul_sq_left,
        hilbertSymbol_mul_sq_right]
      rfl
  rw [hi.nhds_eq_comap, map_one] at h
  filter_upwards [eventually_comap.mp h] with u hu d hd
  have ht := hu d hd
  rw [map_mul, hd] at ht
  exact ht

set_option maxHeartbeats 900000 in
private theorem commuting_sign {ζ : F} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (he : Even n)
    (s : GeneralLinear (r + 1) F) (hs : s ^ n = 1) :
    ∃ c : ℤˣ, ∀ᶠ u in 𝓝 (1 : GeneralLinear (r + 1) F), Commute s u →
      IsRegularSemisimple ((s * u) ^ n) → kpStarSign (s * u) = c := by
  have hann (a : GeneralLinear (r + 1) F) (ha : a ^ n = 1) : aeval a.val (X ^ n - C (1 : F)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← Units.val_pow_eq_pow_val, ha,
      Units.val_one, sub_self]
  have hsp := ((X_pow_sub_one_splits hζ).pow (Fintype.card (Fin (r + 1)))).of_dvd
    (pow_ne_zero _ (X_pow_sub_C_ne_zero hn _))
    (BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero s.val _ (hann s hs))
  obtain ⟨B, z, hz, hzn, hchar⟩ := exists_distinct_scalars s hsp hn hs
  let t := B.blockScalar F z
  have ht : t ^ n = 1 := by
    rw [show t = B.blockScalar F z from rfl, ← map_pow, show z ^ n = 1 from funext hzn, map_one]
  have hsq := (separable_X_pow_sub_C (1 : F) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero).squarefree
  obtain ⟨x, hx⟩ := matrixConj_of_squarefree_annihilator_of_charpoly_eq s.val t.val
    hsq (hann s hs) (hann t ht) hchar
  have hx' : (x⁻¹)⁻¹ * s * x⁻¹ = t := by rw [inv_inv]; exact Units.ext hx
  obtain ⟨c,hc⟩ := small_levi B z hzn he
  let k := x⁻¹
  have hl : Tendsto (fun u => k⁻¹ * u * k) (𝓝 1) (𝓝 1) := by
    simpa only [Pi.mul_apply, id_eq, mul_one, inv_mul_cancel] using! ((continuous_const.mul continuous_id).mul continuous_const :
      Continuous (fun u => k⁻¹ * u * k)).tendsto 1
  refine ⟨c, ?_⟩
  filter_upwards [hl.eventually hc] with u hu hsu hr
  have hc' : Commute t (k⁻¹ * u * k) := by
    rw [← hx']
    simpa only [k, MulAut.conj_apply, inv_inv] using hsu.map (MulAut.conj x)
  obtain ⟨d,hd⟩ := mem_levi_of_distinct B z hz _ hc'
  have hg : k⁻¹ * (s * u) * k = t * (k⁻¹ * u * k) := by rw [← hx']; unfold k; group
  have hr' := (isRegularSemisimple_conj_iff k _).mpr hr
  have hp : k⁻¹ * (s * u) ^ n * k = (k⁻¹ * (s * u) * k) ^ n := by
    simpa using (conj_pow (a := k⁻¹) (b := s * u) (i := n)).symm
  rw [hp, hg] at hr'
  rw [← kpStarSign_conj k, hg]
  exact hu d hd hr'

/-- The quadratic sign is constant near any root of one when restricted to
matrices with regular semisimple even power. -/
def KPTorsionStarSignStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} {ζ : F}, 0 < r →
    IsPrimitiveRoot ζ n → 0 < n → Even n → ∀ s : GeneralLinear r F, s ^ n = 1 →
      ∃ c : ℤˣ, ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = c

set_option maxHeartbeats 1000000 in
theorem kpTorsionStarSign : KPTorsionStarSignStatement := by
  intro F _ _ _ _ _ r n ζ hr hζ hn he s hs
  cases r with
  | zero => omega
  | succ r =>
    let A := Matrix (Fin (r + 1)) (Fin (r + 1)) F
    have : IsModuleTopology F A := inferInstanceAs (IsModuleTopology F (Fin (r + 1) → Fin (r + 1) → F))
    have : IsSemisimpleRing (Module.End F (Fin (r + 1) → F)) := IsSemisimpleRing.moduleEnd F _
    have : IsSemisimpleRing A := Matrix.toLinAlgEquiv'.symm.toRingEquiv.isSemisimpleRing
    have hS : (_root_.Algebra.lmul F A s.val).IsSemisimple := by
      apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
        (separable_X_pow_sub_C (1 : F) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero).squarefree
      rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, ← Units.val_pow_eq_pow_val, hs,
        Units.val_one, map_one, map_one, sub_self]
    obtain ⟨c,hc⟩ := commuting_sign hζ hn he s hs
    let Q := fun x : A => ∀ g : Aˣ, g.val = x → IsRegularSemisimple (g ^ n) → kpStarSign g = c
    have H : ∀ᶠ x in 𝓝 s.val, Q x := by
      apply kpEventuallyOfSlice s hS
      · intro u x hx g hg hr
        let w := u⁻¹ * g * u
        have hw : w.val = x := by
          change conjugationHomeomorph u⁻¹ g.val = x
          rw [hg, ← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
        have hwr : IsRegularSemisimple (w ^ n) := by
          have hp : w ^ n = u⁻¹ * g ^ n * u := by
            simpa [w] using (conj_pow (a := u⁻¹) (b := g) (i := n))
          rw [hp, isRegularSemisimple_conj_iff]
          exact hr
        exact (kpStarSign_conj u g).symm.trans (hx w hw hwr)
      · let B := Subalgebra.centralizer F ({s.val} : Set A)
        have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
        have ht : Tendsto (fun X : B => 1 + X.val) (𝓝 0) (𝓝 (1 : A)) := by
          simpa only [Pi.add_apply, Subalgebra.coe_zero, add_zero] using! (continuous_const.add continuous_subtype_val :
            Continuous (fun X : B => (1 : A) + X.val)).tendsto 0
        filter_upwards [ht (hv.isOpenMap.image_mem_nhds (show _ ∈ 𝓝 (1 : Aˣ) from hc))] with X hX
        obtain ⟨u,hu,hu'⟩ := hX
        have hsu : Commute s u := by
          apply Units.ext
          change s.val * u.val = u.val * s.val
          rw [hu']
          exact ((Commute.one_right _).add_right
            ((Subalgebra.mem_centralizer_iff F).mp X.property s.val rfl)).eq
        intro g hg
        have hg' : g = s * u := Units.ext (by rw [Units.val_mul,hu']; exact hg)
        rw [hg']
        exact hu hsu
    refine ⟨c, ?_⟩
    filter_upwards [(Units.continuous_val.tendsto s).eventually H] with g hg
    exact hg g rfl

#check KPTorsionStarSignStatement
end Langlands.KazhdanPatterson
