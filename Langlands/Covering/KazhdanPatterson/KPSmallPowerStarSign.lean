import Langlands.Covering.KazhdanPatterson.KPSmallPowerTransfer
import Langlands.Covering.KazhdanPatterson.KPTorsionStarSign
import Langlands.Covering.KazhdanPatterson.KPInvariantSection

/-! # Limiting quadratic signs above an invariant neighborhood of one -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology BaseChange HarmonicAnalysis UnitConjugation
open JacquetLanglands (IsRegularSemisimple)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}

theorem kpStarSignGerm_conj (u s : GeneralLinear r F) {c : ℤˣ}
    (h : ∀ᶠ g in 𝓝 (u * s * u⁻¹), IsRegularSemisimple (g ^ n) → kpStarSign g = c) :
    ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = c := by
  have hc : Continuous (fun g => u * g * u⁻¹) := (continuous_const.mul continuous_id).mul continuous_const
  filter_upwards [(hc.tendsto s).eventually h] with g hg hr
  have hp : IsRegularSemisimple ((u * g * u⁻¹) ^ n) := by
    rw [conj_pow]
    simpa only [inv_inv] using (isRegularSemisimple_conj_iff u⁻¹ _).mpr hr
  simpa only [inv_inv] using (kpStarSign_conj u⁻¹ g).symm.trans (by simpa only [inv_inv] using hg hp)

/-- A neighborhood whose closed conjugation saturation gives every root a
limiting sign along the regular-power locus. -/
def KPSmallPowerStarSignStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} {ζ : F}, 0 < r →
    IsPrimitiveRoot ζ n → 0 < n → Even n →
    ∃ W ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) F), ∀ s : GeneralLinear r F,
      s.val ^ n ∈ closure (conjugationSaturation W) →
      ∃ c : ℤˣ, ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = c

set_option maxHeartbeats 800000 in
theorem kpSmallPowerStarSign : KPSmallPowerStarSignStatement := by
  intro F _ _ _ _ _ r n ζ hr hζ hn he
  let R := Matrix (Fin r) (Fin r) F
  let G := GeneralLinear r F
  have : NeZero r := ⟨hr.ne'⟩
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  have : IsSemisimpleRing (Module.End F (Fin r → F)) := IsSemisimpleRing.moduleEnd F _
  have : IsSemisimpleRing R := Matrix.toLinAlgEquiv'.symm.toRingEquiv.isSemisimpleRing
  let U := {s : G | ∃ c : ℤˣ, ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = c}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨c,hc⟩
    exact (eventually_eventually_nhds.mpr hc).mono (fun t ht => ⟨c,ht⟩)
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  have ht (a : R) (ha : a ^ n = 1) : a ∈ Units.val '' U := by
    have ha' : IsUnit a := (isUnit_pow_iff hn.ne').mp (by rw [ha]; exact isUnit_one)
    have heq : ha'.unit ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha)
    exact ⟨ha'.unit,kpTorsionStarSign hr hζ hn he _ heq,rfl⟩
  obtain ⟨V,hV,D,hd⟩ := kpSmallPowerDomain F hn (hv.isOpenMap _ hu) ht
  let T := conjugationSaturation (interior V)
  have hT : IsOpen T := isOpen_iUnion fun u => (conjugationHomeomorph u).isOpenMap _ isOpen_interior
  have h1 := subset_conjugationSaturation _ (mem_interior_iff_mem_nhds.mpr hV)
  have hc (u : Rˣ) (x : R) (hx : x ∈ T) : conjugationHomeomorph u x ∈ T := by
    obtain ⟨v,y,hy,hvy⟩ := mem_conjugationSaturation_iff.mp hx
    exact mem_conjugationSaturation_iff.mpr ⟨u*v,y,hy,by
      rw [← hvy]; exact conjugationHomeomorph_mul _ _ _⟩
  obtain ⟨W,hW,hw,hsub,hs⟩ := kpInvariantClopenAtOne F hT h1 hc
  refine ⟨W,hW.isOpen.mem_nhds hw,fun s hpow => ?_⟩
  have hmem : s.val ^ n ∈ T := by
    apply hsub
    refine closure_minimal ?_ hW.isClosed hpow
    intro y hy
    obtain ⟨u,x,hx,rfl⟩ := mem_conjugationSaturation_iff.mp hy
    exact hs u x hx
  obtain ⟨v,y,hy,heq⟩ := mem_conjugationSaturation_iff.mp hmem
  have hd' : s.val ∈ D.domain := by
    have h : conjugationHomeomorph v⁻¹ s.val ∈ D.domain := by
      apply D.contains
      change (unitConjugationAlgEquiv (F := F) v⁻¹ s.val) ^ n ∈ V
      rw [← map_pow,← heq]
      change conjugationHomeomorph v⁻¹ (conjugationHomeomorph v y) ∈ V
      rw [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
      exact interior_subset hy
    simpa only [← conjugationHomeomorph_mul,mul_inv_cancel,conjugationHomeomorph_one] using
      D.stable v _ h
  obtain ⟨u,g,⟨c,hc'⟩,hg⟩ := hd s.val hd'
  have hg' : g = u * s * u⁻¹ := Units.ext hg
  subst g
  exact ⟨c,kpStarSignGerm_conj u s hc'⟩

end Langlands.KazhdanPatterson
