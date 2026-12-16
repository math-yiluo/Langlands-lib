import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
import Langlands.Covering.KazhdanPatterson.KPSectionCartanTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreScalarPower

/-! # Determinant support of the central and compact Cartan tests -/

noncomputable section
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Hecke.TestFunction HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "O" => FML.ringOfIntegers F
local notation "K" => integralSubgroup (Fin r) O
local notation "U" => FML.unitGroup F

/-- After a scalar translation the determinant is in the same unit class as that of `t`. -/
def HasKPCartanShift (x t : G) : Prop :=
  ∃ s : Fˣ, determinant (scalar s * x) / determinant t ∈ U

omit [ValuativeRel F] in
private theorem det_ratio (t k l : G) (a : Fˣ) :
    determinant (k * t * scalar a * l) / determinant t = determinant (k*l) * a ^ r := by
  rw [map_mul, map_mul, map_mul, map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [div_eq_iff_eq_mul]
  ac_rfl

private theorem det_unit {k : G} (hk : k ∈ K) : determinant k ∈ U :=
  (mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup O hk)

private theorem scalar_integral (hr : 0 < r) {t k l : G} {a : Fˣ} (hk : k ∈ K) (hl : l ∈ K)
    (hd : determinant (k * t * scalar a * l) / determinant t ∈ U) : (scalar a : G) ∈ K := by
  rw [det_ratio] at hd
  have h := (U).mul_mem ((U).inv_mem (det_unit ((K).mul_mem hk hl))) hd
  rw [inv_mul_cancel_left] at h
  rw [← diagonalUnits_const_eq_scalar, diagonalUnits_mem_integralSubgroup_iff]
  exact fun _ => mem_unitGroup_of_pow_mem hr.ne' h

private theorem shift_of_det {x t k : G} {a s : Fˣ} {m : ℕ} (hm : m ≠ 0) (hk : k ∈ K)
    (hd : (determinant x / determinant t) ^ m = determinant k * a ^ r)
    (hs : s ^ m * a ∈ U) : HasKPCartanShift x t := by
  refine ⟨s, mem_unitGroup_of_pow_mem hm ?_⟩
  rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, mul_div_assoc,
    mul_pow, hd, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [mul_left_comm, ← mul_pow]
  exact (U).mul_mem (det_unit hk) ((U).pow_mem hs r)

private theorem scalar_shift {a v y u : Fˣ} {c : ℤ} (hu : u ∈ U)
    (hd : y ^ n = u * a ^ r) (hv : v ^ n = a ^ ((r : ℤ) - 1 + 2 * r * c)) :
    ∃ s : Fˣ, s ^ n * a ∈ U := by
  let d := 2 * c + 1
  refine ⟨v / y ^ d, ?_⟩
  have hp : (y ^ d) ^ n = (y ^ n) ^ d := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm d, zpow_mul, zpow_natCast]
  rw [div_pow, hp, hd, mul_zpow, hv, ← zpow_natCast a r, ← zpow_mul,
    show (r : ℤ) * d = (r - 1 + 2 * r * c) + 1 by unfold d; ring, zpow_add a _ 1, zpow_one]
  convert (U).inv_mem ((U).zpow_mem hu d) using 1
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem IsSphericalCosetFunction.hasKPCartanShift {χ : Fˣ →* ℂˣ} {t x g : G} {b : ℂ} {φ : G → ℂ}
    (hφ : IsSphericalCosetFunction K scalar χ t b φ) (hd : determinant g = determinant x)
    (hg : φ g ≠ 0) : HasKPCartanShift x t := by
  obtain ⟨k,hk,l,hl,a,he⟩ := of_not_not (mt (hφ.2 g) hg)
  refine shift_of_det (s := a⁻¹) (a := a) one_ne_zero ((K).mul_mem hk hl) ?_ ?_
  · rw [pow_one, ← hd, he, det_ratio]
  · rw [pow_one, inv_mul_cancel]
    exact (U).one_mem

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
local notation "Z" => Subgroup.center σ.Extension

include hD in
/-- The projection of a nonzero covered Cartan value at a powered determinant
forces the same scalar shift as on the ordinary group. -/
theorem IsSphericalCosetFunction.cover_hasKPCartanShift (hr : 0 < r) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (c : ℤ) (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a)
    {χt : Z →* ℂˣ} {t x : G} {b : ℂ} {φ : σ.Extension → ℂ}
    (hφ : IsSphericalCosetFunction D.lift.range (Z).subtype χt (sectionMap σ (t ^ n)) b φ)
    {g : σ.Extension} (hd : determinant (projection σ g) = determinant x ^ n)
    (hg : φ g ≠ 0) : HasKPCartanShift x t := by
  obtain ⟨k,⟨i,rfl⟩,l,⟨j,rfl⟩,z,he⟩ := of_not_not (mt (hφ.2 g) hg)
  obtain ⟨a, ha, v, hv⟩ :=
    (cover_mem_center_iff_scalar_power σ H c hσ hr hskew n hn hA hrad z.val).mp z.property
  change projection σ z.val = scalar a at ha
  have hi : i.val ∈ K := hD.1 ▸ i.property
  have hj : j.val ∈ K := hD.1 ▸ j.property
  have heq : (determinant x / determinant t) ^ n = determinant (i.val*j.val) * a ^ r := by
    rw [div_pow, ← hd, ← map_pow, he]
    simp only [map_mul (projection σ), D.projects, projection_sectionMap, Subgroup.subtype_apply, ha]
    exact det_ratio (t^n) i.val j.val a
  have hk := (K).mul_mem hi hj
  obtain ⟨s, hs⟩ := scalar_shift (det_unit hk) heq hv
  exact shift_of_det (fun h => hn (by rw [h, Nat.cast_zero])) hk heq hs

/-- On its determinant class a central basis element is an ordinary compact double coset. -/
theorem IsSphericalCosetFunction.eq_compact_cartan (hr : 0 < r)
    (J : OpenSubgroup G) (hJ : J.toSubgroup = K) (hJc : IsCompact (J : Set G))
    {χ : Fˣ →* ℂˣ} {t g : G} {b : ℂ} {φ : G → ℂ}
    (hφ : IsSphericalCosetFunction K scalar χ t b φ) (hd : determinant g / determinant t ∈ U) :
    φ g = b * doubleCosetIndicator J hJc t g := by
  rw [doubleCosetIndicator_apply]
  by_cases h : g ∈ doubleCosetSet J t
  · rw [Set.indicator_of_mem h, mul_one]
    obtain ⟨k,hk,l,hl,rfl⟩ := (mem_doubleCosetSet J t g).mp h
    simpa only [map_one, mul_one, inv_one, Units.val_one] using
      hφ.1 k (hJ ▸ (show k ∈ J.toSubgroup from hk)) l (hJ ▸ (show l ∈ J.toSubgroup from hl)) 1
  rw [Set.indicator_of_notMem h, mul_zero]
  apply hφ.2
  rintro ⟨k,hk,l,hl,a,rfl⟩
  have ha := scalar_integral hr hk hl hd
  apply h
  rw [mem_doubleCosetSet]
  refine ⟨k, ?_, scalar a * l, ?_, mul_assoc _ _ _⟩
  · change k ∈ J.toSubgroup
    rwa [hJ]
  · change _ ∈ J.toSubgroup
    rw [hJ]
    exact (K).mul_mem ha hl

include hD in
private theorem exists_kernel_translate (hr : 0 < r) {χt : Z →* ℂˣ}
    {t g : σ.Extension} {φ : σ.Extension → ℂ} {b : ℂ}
    (hφ : IsSphericalCosetFunction D.lift.range (Z).subtype χt t b φ)
    (hd : determinant (projection σ g) / determinant (projection σ t) ∈ U) (hg : φ g ≠ 0) :
    letI := D.topology
    ∃ a, inl σ a * g ∈ doubleCosetSet (kpLiftOpenSubgroup σ D) t := by
  let _ := D.topology
  obtain ⟨k,⟨i,rfl⟩,l,⟨j,rfl⟩,z,he⟩ := of_not_not (mt (hφ.2 g) hg)
  have hz := σ.right_mem_center z.property
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, hu⟩ := hz
  change scalar u = projection σ z.val at hu
  have hi : i.val ∈ K := hD.1 ▸ i.property
  have hj : j.val ∈ K := hD.1 ▸ j.property
  have hmem : projection σ z.val ∈ D.base.toSubgroup := by
    rw [hD.1, ← hu]
    rw [he] at hd
    simp only [map_mul (projection σ), D.projects, Subgroup.subtype_apply, ← hu] at hd
    exact scalar_integral hr hi hj hd
  let k : D.base := ⟨_,hmem⟩
  let w := D.lift k * z.val⁻¹
  have hw : projection σ w = 1 := by
    rw [map_mul, D.projects, map_inv]
    exact mul_inv_cancel _
  have hw' : inl σ w.left = w := NormalizedTwoCocycle.Extension.ext rfl hw.symm
  refine ⟨w.left, (mem_doubleCosetSet _ _ _).mpr ⟨D.lift i, ⟨i,rfl⟩, D.lift (k*j), ⟨k*j,rfl⟩, ?_⟩⟩
  rw [he, Subgroup.subtype_apply, ← mul_assoc, ← mul_assoc,
    ← Subgroup.mem_center_iff.mp (σ.inl_mem_center w.left) (D.lift i * t),
    mul_assoc (D.lift i * t), hw', show w * z.val = D.lift k from inv_mul_cancel_right _ _,
    map_mul, mul_assoc]

/-- On the determinant class of the representative, the central function equals
the unaveraged anti-genuine sum of the compact indicator. -/
theorem IsSphericalCosetFunction.eq_cover_compact_cartan {m : ℕ}
    [Fintype (rootsOfUnity n F)] {τ : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F)}
    {L : LocalSplitData (projection τ)} {hn : (n : F) ≠ 0}
    (hL : IsKPNormalizedIntegralSplitData τ L hn)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {χt : Subgroup.center τ.Extension →* ℂˣ}
    (hε : ∀ a, χt ⟨inl τ a, τ.inl_mem_center a⟩ = ε.val a)
    (a : Fin (m+1) → Fˣ) {φ : τ.Extension → ℂ}
    (hφ : IsSphericalCosetFunction L.lift.range (Subgroup.center τ.Extension).subtype χt
      (sectionMap τ (diagonalUnits (a ^ n))) (kpDiagonalHalfModulus F (a ^ n)) φ)
    {g : τ.Extension} (hd : determinant (projection τ g) / determinant (diagonalUnits (a ^ n)) ∈ U) :
    letI := L.topology
    φ g = kpSectionCoverCartanTest hL ε.val a g := by
  let _ := L.topology
  let _ := L.isTopologicalGroup
  let _ := L.t2Space
  let t := sectionMap τ (diagonalUnits (a ^ n))
  let J := kpLiftOpenSubgroup τ L
  let b := (kpDiagonalHalfModulus F (a ^ n) : ℂ)
  have hb : b ≠ 0 := kpDiagonalHalfModulus_ne_zero _
  have he (u : rootsOfUnity n F) (hu : inl τ u * g ∈ doubleCosetSet J t) :
      φ g = (ε.val u : ℂ) * b := by
    have he' : φ (inl τ u * g) = b := by
      obtain ⟨i,hi,j,hj,hij⟩ := (mem_doubleCosetSet J t _).mp hu
      rw [hij]
      simpa only [map_one, inv_one, mul_one, Units.val_one] using hφ.1 i hi j hj 1
    have hc := hφ.center_mul Subtype.property ⟨inl τ u, τ.inl_mem_center u⟩ g
    rw [Subgroup.subtype_apply, he', hε, Units.val_inv_eq_inv_val] at hc
    rw [hc, mul_inv_cancel_left₀ (Units.ne_zero _)]
  change φ g = (Fintype.card (rootsOfUnity n F) : ℂ) * antiGenuineProjection (inl τ) ε.val
    (b • doubleCosetIndicator J (isCompact_kpLiftOpenSubgroup hL) t) g
  rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
  change φ g = ∑ u, (ε.val u : ℂ) * (b * (doubleCosetSet J t).indicator
    (fun _ => (1 : ℂ)) (inl τ u * g))
  by_cases h : ∃ u, inl τ u * g ∈ doubleCosetSet J t
  · obtain ⟨u, hu⟩ := h
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u), Set.indicator_of_mem hu, mul_one]
    · exact he u hu
    intro v _ hv
    have hzero : inl τ v * g ∉ doubleCosetSet J t := by
      intro h'
      exact hv (ε.property (Units.ext (mul_right_cancel₀ hb ((he v h').symm.trans (he u hu)))))
    rw [Set.indicator_of_notMem hzero, mul_zero, mul_zero]
  · have h0 : φ g = 0 := by
      by_contra hg
      exact h (exists_kernel_translate hL (Nat.succ_pos _) hφ (g := g) (by rwa [projection_sectionMap]) hg)
    rw [h0]
    symm
    exact Finset.sum_eq_zero fun u _ => by
      rw [Set.indicator_of_notMem (fun hu => h ⟨u,hu⟩), mul_zero, mul_zero]

section Match
open _root_.MeasureTheory QuotientIntegration TraceFormula JacquetLanglands KTheory
open private determinant_conj from Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable [CharZero F] [NeZero n] [Fintype (rootsOfUnity n F)] {m : ℕ}
  (κ : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "G₀" => GeneralLinear (m+1) F
local notation "K₀" => integralSubgroup (Fin (m+1)) O
local notation "τ" => κ.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn κ H c

/-- A compact Cartan match on the determinant class of its representative gives
orbital transfer for the corresponding basis pair with compatible central characters. -/
theorem kpStarOrbitalMatch_cartan_of_compact (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hτ : ∀ t u : Fin (m+1) → Fˣ, (τ) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hA : ∀ u : rootsOfUnity n F, u ^ n = 1)
    {L : LocalSplitData (projection (τ))} (hL : IsKPNormalizedIntegralSplitData (τ) L hn)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {χ : Fˣ →* ℂˣ} {χt : Subgroup.center (τ).Extension →* ℂˣ}
    (hε : ∀ a, χt ⟨inl (τ) a, (τ).inl_mem_center a⟩ = ε.val a)
    (hc : ∀ s, χt ⟨scalarPowerLift (τ) n s, scalarPowerLift_mem_center (τ) n hA s⟩ = χ s)
    (J : OpenSubgroup (G₀)) (hJ : J.toSubgroup = K₀) (hJc : IsCompact (J : Set (G₀)))
    (a : Fin (m+1) → Fˣ) {φ : (G₀) → ℂ} {φt : (τ).Extension → ℂ}
    (hφ : IsSphericalCosetFunction (K₀) scalar χ (diagonalUnits a) (kpDiagonalHalfModulus F a) φ)
    (hφt : IsSphericalCosetFunction L.lift.range (Subgroup.center (τ).Extension).subtype χt
      (sectionMap (τ) (diagonalUnits (a ^ n))) (kpDiagonalHalfModulus F (a ^ n)) φt)
    (hcompact : letI := L.topology
      ∀ x : (G₀), IsRegularSemisimple (x ^ n) → determinant x / determinant (diagonalUnits a) ∈ U →
      KPHeckeIntegralIdentity (τ)
        (fun y => (kpDiagonalHalfModulus F a : ℂ) * doubleCosetIndicator J hJc (diagonalUnits a) y)
        (kpSectionCoverCartanTest hL ε.val a) x ((S) x)) :
    KPStarOrbitalMatch hn κ H c φ φt := by
  let _ := L.topology
  intro x hx
  by_cases hs : HasKPCartanShift x (diagonalUnits a)
  · obtain ⟨s, hs⟩ := hs
    apply kpHeckeIntegralIdentity_of_scalar_mul hn κ H c hA s x φ φt χ χt (hc s)
      (hφ.center_mul (fun u => (GeneralLinear.scalarToCenter u).property) s)
      (hφt.center_mul Subtype.property ⟨_, scalarPowerLift_mem_center (τ) n hA s⟩)
      (kpRegularStarScalarLaw hn κ H c hζ hH hτ hA s x hx)
    let y := scalar s * x
    have hy : IsRegularSemisimple (y ^ n) := by
      have hcomm : Commute (scalar s) x := Matrix.GeneralLinearGroup.scalar_commute _ _
      rw [hcomm.mul_pow, ← map_pow]
      exact BaseChange.isRegularSemisimple_scalar_mul hx _
    intro ν hν hi
    have hlin : orbitalIntegral y ν φ = orbitalIntegral y ν
        (fun u => (kpDiagonalHalfModulus F a : ℂ) * doubleCosetIndicator J hJc (diagonalUnits a) u) := by
      apply integral_congr_ae
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h g =>
        exact hφ.eq_compact_cartan (Nat.succ_pos m) J hJ hJc (g := g⁻¹ * y * g)
          (by rw [determinant_conj]; exact hs)
    have hcov : coverOrbitalIntegral (τ) y ((S) y) ν φt =
        coverOrbitalIntegral (τ) y ((S) y) ν (kpSectionCoverCartanTest hL ε.val a) := by
      apply integral_congr_ae
      filter_upwards with q
      apply hφt.eq_cover_compact_cartan hL ε hε a
      rw [map_mul (projection (τ)), map_mul (projection (τ)), map_inv (projection (τ)),
        projection_sectionMap, projection_kpTwistedStarMap, determinant_conj, map_pow, map_pow, map_pow,
        ← div_pow]
      exact (U).pow_mem hs n
    rw [hlin, hcov]
    exact hcompact y hy hs ν hν hi
  · intro ν _ _
    have ho : orbitalIntegral x ν φ = 0 := by
      have hf : twistedOrbitFunction (MonoidHom.id (G₀)) x φ = 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h g =>
          change φ (g⁻¹ * x * g) = 0
          exact of_not_not fun h => hs (hφ.hasKPCartanShift (determinant_conj g x) h)
      simp only [orbitalIntegral, twistedOrbitalIntegral, hf, Pi.zero_apply, integral_zero]
    have ht : coverOrbitalIntegral (τ) x ((S) x) ν φt = 0 := by
      have hφt' := hφt
      rw [map_pow] at hφt'
      have hf (g : G₀) : φt ((sectionMap (τ) g)⁻¹ * (S) x * sectionMap (τ) g) = 0 := by
        by_contra hg
        apply hs
        refine hφt'.cover_hasKPCartanShift hL (Nat.succ_pos m) H c hτ
          (kpHilbertPairing_skew hζ H hH) hA (kpHilbertPairing_radical hζ H hH) ?_ hg
        rw [map_mul (projection (τ)), map_mul (projection (τ)), map_inv (projection (τ)),
          projection_sectionMap, projection_kpTwistedStarMap,
          determinant_conj, map_pow]
      simp only [coverOrbitalIntegral, hf, integral_zero]
    rw [ht, ho, mul_zero, mul_zero]

end Match
end Langlands.KazhdanPatterson
