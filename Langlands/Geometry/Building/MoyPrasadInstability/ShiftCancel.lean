import Langlands.Geometry.Building.KPLieFiltrationLeftContinuity

/-! # Cancelling the uniformizer shift on real-depth Lie lattices -/

noncomputable section

universe u

open AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {L : P.LieFiltrationData}

private theorem mem_of_pow_smul_mem_lieFiltration (hL : L.IsPeriodic) {x : P.Apartment}
    {π : 𝒪[F]} (hπ : Irreducible π) (n : ℕ) {r : NNReal}
    {X : GenericLie 𝒪[F] G} (hX : (π ^ n) • X ∈ L.lieFiltration x (r + n)) :
    X ∈ L.lieFiltration x r := by
  induction n with
  | zero => simpa only [pow_zero, one_smul, Nat.cast_zero, add_zero] using hX
  | succ n ih =>
    apply ih
    apply mem_of_smul_mem_maximalIdeal_smul hπ
    rw [← hL x (r + n)]
    simpa only [pow_succ', mul_smul, Nat.cast_succ, ← add_assoc] using hX

private theorem mem_real_of_pow_smul_mem (hL : L.IsPeriodic) {x : P.Apartment}
    {π : 𝒪[F]} (hπ : Irreducible π) (n : ℕ) {r : ℝ} (hn : indexShift r ≤ n)
    {X : GenericLie 𝒪[F] G} (hX : (π ^ n) • X ∈ L.lieFiltrationReal x (r + n)) :
    X ∈ L.lieFiltrationReal x r := by
  let d := n - indexShift r
  have hd : d + indexShift r = n := Nat.sub_add_cancel hn
  have hr : ((shiftedIndex r + d : NNReal) : ℝ) = r + n := by
    have hd' : (d : ℝ) + (indexShift r : ℝ) = n := by exact_mod_cast hd
    push_cast
    change (r + (indexShift r : ℝ)) + (d : ℝ) = r + (n : ℝ)
    linarith
  have hy : (π ^ d) • ((π ^ indexShift r) • X) ∈
      L.lieFiltration x (shiftedIndex r + d) := by
    rw [← L.lieFiltrationReal_coe, hr, ← mul_smul, ← pow_add, hd]
    exact hX
  have hz : (π ^ indexShift r) • X ∈ L.lieFiltration x (shiftedIndex r) :=
    mem_of_pow_smul_mem_lieFiltration hL hπ d hy
  rw [mem_lieFiltrationReal]
  intro a ha
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow] at ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [mul_smul]
  exact Submodule.smul_mem _ b hz

/-- A uniformizer power shift reflects membership in the strict Lie lattice
when the shifted depth is nonnegative. -/
theorem mem_plusReal_of_pow_smul_mem (hL : L.IsPeriodic) {x : P.Apartment}
    {π : 𝒪[F]} (hπ : Irreducible π) (n : ℕ) {r : ℝ} (hn : indexShift r ≤ n)
    {X : GenericLie 𝒪[F] G} (hX : (π ^ n) • X ∈ L.lieFiltrationPlusReal x (r + n)) :
    X ∈ L.lieFiltrationPlusReal x r := by
  obtain ⟨s, hs, hmem⟩ := (L.mem_lieFiltrationPlusReal hL
    (x := x) (r := r + n) (X := (π ^ n) • X)).mp hX
  let t := s - (n : ℝ)
  have ht : r < t := by dsimp only [t]; linarith
  have he : t + (n : ℝ) = s := sub_add_cancel _ _
  have ht' : indexShift t ≤ n := (Nat.ceil_mono (neg_le_neg ht.le)).trans hn
  apply L.lieFiltrationReal_le_lieFiltrationPlusReal x ht
  exact mem_real_of_pow_smul_mem hL hπ n ht' (he.symm ▸ hmem)

end Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
