import Langlands.Covering.KazhdanPatterson.KPCoordinateComparisonOfSymbols
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Block comparisons for finite-exponent Kazhdan–Patterson covers -/

noncomputable section

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle (MapData)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommGroup A]
  {G : ι → Type*} [∀ i, Group (G i)] (σ τ : CentralTwoCocycle (∀ i, G i) A)

local notation "Q" => comparisonRatio σ τ

variable (m : ∀ i, MapData (σ.pullback (MonoidHom.mulSingle G i)) (τ.pullback (MonoidHom.mulSingle G i))
  (MonoidHom.id A) (MonoidHom.id (G i)))

private def ratioLiftOfBlockComparison (i : ι) : G i →* (Q).Extension where
  toFun x := ⟨(m i).cochain x, MonoidHom.mulSingle G i x⟩
  map_one' := NormalizedTwoCocycle.Extension.ext (m i).cochain_one ((MonoidHom.mulSingle G i).map_one)
  map_mul' x y := by
    apply NormalizedTwoCocycle.Extension.ext
    · have h : σ (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G i y) * (m i).cochain (x * y) =
          (m i).cochain x * (m i).cochain y * τ (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G i y) := (m i).compatible x y
      change (m i).cochain (x * y) = (m i).cochain x * (m i).cochain y * (Q) (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G i y)
      rw [comparisonRatio_apply, div_eq_mul_inv]
      calc
        _ = (σ (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G i y) * (m i).cochain (x * y)) *
            (σ (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G i y))⁻¹ :=
          (mul_inv_cancel_comm _ _).symm
        _ = _ := by rw [h]; exact mul_assoc _ _ _
    · exact (MonoidHom.mulSingle G i).map_mul x y

variable (hcross : ∀ i j, i ≠ j → ∀ (x : G i) (y : G j),
  σ (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G j y) / σ (MonoidHom.mulSingle G j y, MonoidHom.mulSingle G i x) = τ (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G j y) / τ (MonoidHom.mulSingle G j y, MonoidHom.mulSingle G i x))

omit [Fintype ι] in
include hcross in
private theorem ratioLiftOfBlockComparison_commute :
    Pairwise fun i j => ∀ x y, Commute (ratioLiftOfBlockComparison σ τ m i x)
      (ratioLiftOfBlockComparison σ τ m j y) := by
  intro i j hij x y
  apply NormalizedTwoCocycle.Extension.ext
  · change (m i).cochain x * (m j).cochain y * (Q) (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G j y) =
      (m j).cochain y * (m i).cochain x * (Q) (MonoidHom.mulSingle G j y, MonoidHom.mulSingle G i x)
    have h : (Q) (MonoidHom.mulSingle G i x, MonoidHom.mulSingle G j y) = (Q) (MonoidHom.mulSingle G j y, MonoidHom.mulSingle G i x) := by
      rw [comparisonRatio_apply, comparisonRatio_apply]
      exact div_eq_div_iff_div_eq_div.mp (hcross i j hij x y).symm
    rw [h, mul_comm ((m i).cochain x) ((m j).cochain y)]
  · exact (Pi.mulSingle_commute hij x y).eq

include hcross in
/-- Comparisons on each block assemble into a comparison on the product when the distinct
block commutators agree. -/
def productComparisonOfBlockMaps : MapData σ τ (MonoidHom.id A) (MonoidHom.id (∀ i, G i)) := by
  let s := MonoidHom.noncommPiCoprod (ratioLiftOfBlockComparison σ τ m)
    (ratioLiftOfBlockComparison_commute σ τ m hcross)
  have hs : (projection Q).comp s = MonoidHom.id (∀ i, G i) := by
    apply MonoidHom.pi_ext
    intro i x
    change projection Q (s (Pi.mulSingle i x)) = Pi.mulSingle i x
    rw [show s (Pi.mulSingle i x) = ratioLiftOfBlockComparison σ τ m i x from
      MonoidHom.noncommPiCoprod_mulSingle _ i x]
    rfl
  exact comparisonMapDataOfRatioSection σ τ s (DFunLike.congr_fun hs)

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle (MapData)
open CentralTwoCocycle

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {s : ℕ} (B : BlockShape s)
  (hc : ∀ r, (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : ∀ r, (typeASteinbergProjection r F).ker →* A)
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)

local notation "K" => fun r => steinbergKPCocycle (hc r) (ρ r) n hn hA H 0
local notation "G" => fun r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)
local notation "β" => blockLeviCocycle B (fun i => K (BlockShape.size B i)) H c

private theorem kpCocycle_zero_mul_det (r : ℕ) (g h : GeneralLinear r F) :
    G r (g, h) = steinbergKPCocycle (hc r) (ρ r) n hn hA H c (g, h) := by
  simp only [steinbergKPCocycle, powerBruhatKPCocycle, twistedSectionCocycle, twistedPullbackCocycle,
    CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, zero_add]
  rw [add_comm c 1, zpow_add, mul_assoc]

variable (skew : ∀ x y, H x y * H y x = 1)
  (hsym : ∀ r α x y, ρ r (typeASteinbergDefect α x y) = H⁻¹ x y)

include skew hsym in
/-- A standard covered Levi comparison for the normalized KP cocycles, obtained by assembling
coordinate maps whose coroot symbols agree. -/
def kpBlockComparisonOfSymbols : MapData β (G s) (MonoidHom.id A) (B.leviEmbedding F) := by
  let τ := (G s).pullback (B.leviEmbedding F)
  have hinv (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    change (H x y)⁻¹ * (H y x)⁻¹ = 1
    simpa only [mul_inv_rev, mul_comm, inv_one] using congrArg Inv.inv (skew x y)
  have hskew (x y : Fˣ) : H y x = (H x y)⁻¹ := eq_inv_of_mul_eq_one_left (skew y x)
  let m (i : Fin B.length) : MapData ((β).pullback (leviBlockInclusion B i))
      (τ.pullback (leviBlockInclusion B i)) (MonoidHom.id A) (MonoidHom.id (GeneralLinear (B.size i) F)) := by
    let a := leviBlockOffset B i
    let ha := leviBlockOffset_add_size_le B i
    let b := kpCoordinateComparisonOfSymbols (B.positive i) (hc (B.size i)) (hc s)
      (ρ (B.size i)) (ρ s) n hn hA a ha H c (fun α x y => (hsym _ α x y).trans (hsym _ _ x y).symm)
    refine ⟨b.cochain, fun _ _ => rfl, fun x y => ?_⟩
    change β (leviBlockInclusion B i x, leviBlockInclusion B i y) * b.cochain (x * y) =
      b.cochain x * b.cochain y * G s (ambientBlock B i x, ambientBlock B i y)
    rw [blockLeviCocycle_single, ambientBlock_eq_interval, kpCocycle_zero_mul_det, kpCocycle_zero_mul_det]
    exact b.compatible x y
  have hdiag (x y : Fin s → Fˣ) : G s (diagonalUnits x, diagonalUnits y) = torusPairing H c x y := by
    rw [kpCocycle_zero_mul_det]
    exact steinbergKPCocycle_diagonal (hc s) (ρ s) n hn hA H c (fun _ _ _ => hsym s _ _ _) hinv x y
  have hcross (i j : Fin B.length) (hij : i ≠ j) (x : GeneralLinear (B.size i) F) (y : GeneralLinear (B.size j) F) :
      β (leviBlockInclusion B i x, leviBlockInclusion B j y) / β (leviBlockInclusion B j y, leviBlockInclusion B i x) =
        ambientBlockCocycleRatio B (G s) i j x y :=
    (blockLeviCocycle_cross_ratio B (fun i => K (B.size i)) H c hskew hij x y).trans
      (ambientCrossBlockRatio B (G s) H c hdiag hskew n hn hA hij x y).symm
  let d := productComparisonOfBlockMaps β τ m hcross
  exact ⟨d.cochain, fun _ _ => rfl, d.compatible⟩

end Langlands.KazhdanPatterson
