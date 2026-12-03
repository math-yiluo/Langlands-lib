import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConstantTermChamberShift
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConstantTermPolynomialBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviXiCentral
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakPartShiftBound

/-! # The polynomial weak-term bound on the Levi chamber -/

noncomputable section

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

universe u

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.BruhatTits.DynamicUnipotentContainment
open Langlands.GroupScheme Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} {J : Set (characterLattice S)}
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem rationalHeight_pow_le (x : rationalPoints G) (n : ℕ) :
    rationalHeight (F := F) ρ (x ^ n) ≤ (n : ℝ) * rationalHeight (F := F) ρ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (rationalHeight_mul_le ρ (x ^ n) x).trans (add_le_add_left ih _)

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {ζ : cocharacterLattice S} (hζ : IsStandardCocharacter i ν J ζ)
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  (hM : standardLevi i ν J = Dynamic.centralizer χ)
  (τ : Fˣ)
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hMK : IsIwasawaPair ((standardParabolicPoints i ν ∅).subgroupOf (standardLeviPoints i ν J))
    (K.toSubgroup.subgroupOf (standardLeviPoints i ν J)))

set_option hygiene false in
local notation "inc" => minimalLeviInclusion hG hi hν J
set_option hygiene false in
local notation "Ξ" => rationalLeviXi hK hMK
set_option hygiene false in
local notation "height" => rationalHeight (F := F) ρ
set_option hygiene false in
local notation "termHeight" m:arg => (1 + height ((m : standardLeviPoints i ν ∅) : rationalPoints G))
set_option hygiene false in
local notation "point" => minimalLeviCocharacterPoint (i := i) (ν := ν) ζ τ
set_option hygiene false in
local notation "z" => dynamicCocharPoint χ τ
set_option hygiene false in
local notation "zHom" => zpowersHom (dynamicLeviPoints χ) z

include hζ in
/-- The shifted-chamber bound on the full constant term, together with uniform split
annihilators, yields a polynomially weighted Levi spherical estimate for the weak part
at every unshifted Levi-dominant uniformizer point. -/
theorem exists_norm_weakPart_le_rationalLeviXi_of_shifted_bound
    (hρ : IsClosedSubgroup ρ) (hχ : χ = CommGroupScheme.groupHom ζ ≫ i)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    {Ω : Type*} (P : Ω → dynamicLeviPoints χ → ℂ)
    (hfull : HasRationalConstantTermPolynomialBound hG hi hν hK hMK ρ
      (fun ω x => P ω ((standardLeviDynamicEquiv χ hM).symm x))) :
    letI := hG.smooth
    HasUniformSplitAnnihilators zHom (Multiplicative.ofAdd (1 : ℤ)) P →
    ∃ B > 0, ∃ d : ℕ, ∀ ω y, (∀ α ∈ J, 0 ≤ latticePairing S α y) →
      ‖weakPart zHom (P ω) ((standardLeviDynamicEquiv χ hM).symm
          (inc (minimalLeviUniformizer y)))‖ ≤
        B * Ξ (inc (minimalLeviUniformizer y)) * termHeight (minimalLeviUniformizer y) ^ d := by
  let := hG.smooth
  let e := standardLeviDynamicEquiv χ hM
  intro hAnn
  obtain ⟨b, hb, B, d, hB⟩ := hfull
  obtain ⟨A, hA, hshift⟩ := rationalConstantTermChamberShift hG hi hν ρ hρ hζ τ hτ b hb
  obtain ⟨C, f, L, hC, _, hwin⟩ := hAnn.exists_norm_weakPart_le_window
  have hz : e z = inc point := by
    apply Subtype.ext
    simp only [coe_minimalLeviInclusion, coe_minimalLeviCocharacterPoint]
    change cocharPoint χ τ = _
    rw [hχ]
  have hzPow (n : ℕ) : inc (point ^ n) ∈ Subgroup.center (standardLeviPoints i ν J) := by
    rw [map_pow inc, ← hz, ← map_pow e, Subgroup.mem_center_iff]
    intro m
    have hc := (dynamicCocharPoint_commute χ τ (e.symm m)).pow_left n
    simpa only [map_mul, MulEquiv.apply_symm_apply] using (congrArg e hc.eq).symm
  have hXi (x : standardLeviPoints i ν ∅) (n : ℕ) : Ξ (inc (x * point ^ n)) = Ξ (inc x) := by
    let m := inc (point ^ n)
    have hp : (m : rationalPoints G) ∈ standardParabolicPoints i ν ∅ :=
      standardLevi_le_standardParabolic i ν ∅ _ (point ^ n).2
    rw [map_mul, Subgroup.mem_center_iff.mp (hzPow n)]
    exact rationalLeviXi_mul_left_of_mem_center hG hi hν K.isOpen hK hζ.subset hMK hp (hzPow n) (inc x)
  have htrans (x : standardLeviPoints i ν ∅) (n : ℕ) :
      e.symm (inc (x * point ^ n)) =
        e.symm (inc x) * (zHom (Multiplicative.ofAdd (1 : ℤ))) ^ n := by
    rw [map_mul inc, map_pow inc, ← hz, map_mul e.symm, map_pow e.symm, MulEquiv.symm_apply_apply,
      zpowersHom_apply, toAdd_ofAdd, zpow_one]
  let B₀ := |B| + 1
  let R := 1 + (A + (L : ℝ)) * height (point : rationalPoints G)
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one <|
    mul_nonneg (add_nonneg hA.le (Nat.cast_nonneg L)) (rationalHeight_nonneg ρ _)
  refine ⟨C * (A + 1) ^ f * B₀ * R ^ d, by positivity, f + d, fun ω y hy => ?_⟩
  let x := minimalLeviUniformizer (i := i) (ν := ν) y
  let s := termHeight x
  let X := Ξ (inc x)
  have hs : 1 ≤ s := by dsimp [s]; linarith [rationalHeight_nonneg ρ (x : rationalPoints G)]
  have hX : 0 < X := rationalLeviXi_pos K.isOpen hK hG hi hν hζ.subset hMK _
  obtain ⟨n, hn, hreg⟩ := hshift y hy
  have hn' : 1 + (n : ℝ) ≤ (A + 1) * s := by
    change (n : ℝ) ≤ A * s at hn
    nlinarith only [hn, hs]
  let W := B₀ * X * (R * s) ^ d
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWbound (k : ℕ) (hk : k < L) :
      ‖P ω (e.symm (inc x) * zHom (Multiplicative.ofAdd (1 : ℤ)) ^ (n + k))‖ ≤ W := by
    rw [← htrans]
    have hσ : termHeight (x * point ^ (n + k)) ≤ R * s := by
      change (n : ℝ) ≤ A * s at hn
      have hk' : (k : ℝ) ≤ L := by exact_mod_cast hk.le
      have ht : (n : ℝ) + k ≤ (A + (L : ℝ)) * s := by
        have hsL := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) L)
        nlinarith only [hn, hk', hsL]
      have hp := rationalHeight_pow_le ρ (point : rationalPoints G) (n + k)
      have hm := rationalHeight_mul_le ρ (x : rationalPoints G)
        ((point : rationalPoints G) ^ (n + k))
      have ht' := mul_le_mul_of_nonneg_right ht (rationalHeight_nonneg ρ (point : rationalPoints G))
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, Nat.cast_add] at hp ⊢
      dsimp only [R, s] at ht' ⊢
      nlinarith only [hp, hm, ht']
    have hbound := hB ω (x * point ^ (n + k)) (hreg k)
    rw [hXi] at hbound
    refine hbound.trans ?_
    have hbase : 0 ≤ termHeight (x * point ^ (n + k)) := by
      exact add_nonneg zero_le_one (rationalHeight_nonneg ρ _)
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (by dsimp [B₀]; linarith [le_abs_self B]) hX.le
    · exact pow_le_pow_left₀ hbase hσ _
    · exact pow_nonneg hbase _
    · exact mul_nonneg hB₀.le hX.le
  have hweak := hwin ω (e.symm (inc x)) n W hW hWbound
  change ‖weakPart zHom (P ω) (e.symm (inc x))‖ ≤
    (C * (A + 1) ^ f * B₀ * R ^ d) * X * s ^ (f + d)
  calc
    _ ≤ C * (1 + (n : ℝ)) ^ f * W := hweak
    _ ≤ C * ((A + 1) * s) ^ f * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hn' _) hC.le) hW
    _ = _ := by dsimp only [W]; rw [mul_pow, mul_pow, pow_add]; ring

end Langlands.HarishChandraSchwartz
