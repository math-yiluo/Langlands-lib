import Langlands.Covering.KazhdanPatterson.BLSBlockFormulaStatement
import Langlands.Covering.KazhdanPatterson.BLSBlockRestrictionProof
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Covering.KazhdanPatterson.SeparatedCocycleValues

/-! # Proof of the normalized block formula on a standard Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {s : ℕ}

private theorem reverse_mixed_zero {r t : ℕ} (a b : ℕ) (hr : 0 < r) (ha : a + r ≤ s) (hb : b + t ≤ s)
    (hab : a + r ≤ b)
    (hc : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : (typeASteinbergProjection s F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (H : Fˣ →* Fˣ →* A) (hs : ∀ i x y, ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = H⁻¹ x y)
    (skew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1) (x : GeneralLinear r F) (y : GeneralLinear t F) :
    steinbergKPCocycle hc ρ n hn hA H 0
      (glCoordinateEmbedding (intervalCoordinateEmbedding b hb) y,
        glCoordinateEmbedding (intervalCoordinateEmbedding a ha) x) = 1 := by
  cases t with
  | zero =>
    have hy : y = 1 := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      exact i.elim0
    rw [hy, map_one, NormalizedTwoCocycle.one_left]
  | succ t =>
    cases r with
    | zero => omega
    | succ r =>
      simpa only [zpow_zero] using (steinbergKPCocycle_separatedIntervals a b ha hb hab hc ρ n hn hA H 0 hs skew x y).2

private theorem steinbergKPCocycle_eq_zero_mul_det
    (hc : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : (typeASteinbergProjection s F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (H : Fˣ →* Fˣ →* A) (c : ℤ) (g h : GeneralLinear s F) :
    steinbergKPCocycle hc ρ n hn hA H c (g, h) =
      steinbergKPCocycle hc ρ n hn hA H 0 (g, h) * determinantTwist H c (g, h) := by
  simp only [steinbergKPCocycle, powerBruhatKPCocycle, twistedSectionCocycle, twistedPullbackCocycle,
    CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, zero_add]
  rw [add_comm c 1, zpow_add, mul_assoc]

/-- Descending multiplication of separated blocks matches both normalized cocycles.
The common determinant pairing supplies the twist of the full Levi. -/
theorem blsBlockFormula_of_finiteCoefficients :
  ∀ {F A : Type u} [Field F] [CommGroup A] {s : ℕ} (_ : 0 < s) (B : BlockShape s)
    (hc : ∀ i, (typeASteinbergProjection (B.size i) F).ker ≤ Subgroup.center (TypeASteinbergGroup (B.size i) F))
    (hc' : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : ∀ i, (typeASteinbergProjection (B.size i) F).ker →* A) (ρ' : (typeASteinbergProjection s F).ker →* A)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ),
    (∀ x y, H x y * H y x = 1) →
    (∀ i α x y, ρ i (typeASteinbergDefect α x y) = H⁻¹ x y) →
    (∀ α x y, ρ' (typeASteinbergDefect α x y) = H⁻¹ x y) →
    ∀ g h : B.Levi F,
      let κ (i : Fin B.length) := steinbergKPCocycle (hc i) (ρ i) n hn hA H 0
      steinbergKPCocycle hc' ρ' n hn hA H c (B.leviEmbedding F g, B.leviEmbedding F h) =
        blockLeviCocycle B κ H c (g, h) := by
  intro F A _ _ s _ B hc hc' ρ ρ' n hn hA H c hskew hρ hρ' g h
  let σ := steinbergKPCocycle hc' ρ' n hn hA H 0
  let κ (i : Fin B.length) := steinbergKPCocycle (hc i) (ρ i) n hn hA H 0
  let β := blockLeviCocycle B κ H 0
  let τ := σ.pullback (B.leviEmbedding F)
  have hskew' (x y : Fˣ) : H y x = (H x y)⁻¹ := eq_inv_of_mul_eq_one_left (hskew y x)
  have hskewInv (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    change (H x y)⁻¹ * (H y x)⁻¹ = 1
    simpa only [mul_inv_rev, mul_comm, inv_one] using congrArg Inv.inv (hskew x y)
  have hρSimple (i : Fin s) (x y : Fˣ) : ρ' (typeASteinbergDefect (TypeARoot.simple i) x y) = H⁻¹ x y :=
    hρ' _ _ _
  have hsame (i : Fin B.length) (x y : GeneralLinear (B.size i) F) :
      β (leviBlockInclusion B i x, leviBlockInclusion B i y) =
        τ (leviBlockInclusion B i x, leviBlockInclusion B i y) := by
    change blockLeviCocycle B κ H 0 (leviBlockInclusion B i x, leviBlockInclusion B i y) =
      σ (ambientBlock B i x, ambientBlock B i y)
    rw [blockLeviCocycle_single, CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, zpow_zero, mul_one,
      ambientBlock_eq_interval]
    exact (blsBlockRestriction_of_finiteCoefficients (leviBlockOffset B i) (B.positive i) (leviBlockOffset_add_size_le B i)
      (hc i) hc' (ρ i) ρ' n hn hA H 0 hskew (hρ i) hρ' x y).symm
  have hcross (i j : Fin B.length) (hij : i ≠ j) (x : GeneralLinear (B.size i) F) (y : GeneralLinear (B.size j) F) :
      β (leviBlockInclusion B i x, leviBlockInclusion B j y) /
        β (leviBlockInclusion B j y, leviBlockInclusion B i x) =
      τ (leviBlockInclusion B i x, leviBlockInclusion B j y) /
        τ (leviBlockInclusion B j y, leviBlockInclusion B i x) := by
    change blockLeviCocycle B κ H 0 (leviBlockInclusion B i x, leviBlockInclusion B j y) /
      blockLeviCocycle B κ H 0 (leviBlockInclusion B j y, leviBlockInclusion B i x) = ambientBlockCocycleRatio B σ i j x y
    exact (blockLeviCocycle_cross_ratio B κ H 0 hskew' hij x y).trans
      (ambientCrossBlockRatio B σ H 0
        (steinbergKPCocycle_diagonal hc' ρ' n hn hA H 0 hρSimple hskewInv) hskew' n hn hA hij x y).symm
  have htail (i : Fin B.length) (x : B.Levi F) (y : GeneralLinear (B.size i) F) (hx : ∀ j ≤ i, x j = 1) :
      β (x, leviBlockInclusion B i y) = τ (x, leviBlockInclusion B i y) := by
    change blockLeviCocycle B κ H 0 (x, leviBlockInclusion B i y) = σ (B.leviEmbedding F x, ambientBlock B i y)
    rw [blockLeviCocycle_tail_single B κ H i x y hx]
    obtain ⟨z, hz⟩ := leviEmbedding_mem_tailRange B i x hx
    change glCoordinateEmbedding (leviTailEmbedding B i) z = B.leviEmbedding F x at hz
    rw [← hz, ambientBlock_eq_interval]
    let a := leviBlockOffset B i
    let b := a + B.size i
    have hb : b + (s - b) ≤ s := by
      have := leviBlockOffset_add_size_le B i
      dsimp [b, a]; omega
    exact (reverse_mixed_zero a b (B.positive i) (leviBlockOffset_add_size_le B i) hb le_rfl
      hc' ρ' n hn hA H hρSimple hskewInv y z).symm
  have h0 : σ (B.leviEmbedding F g, B.leviEmbedding F h) = blockLeviCocycle B κ H 0 (g, h) :=
    (CentralTwoCocycle.productCocycle_eq_of_tail β τ hsame hcross htail g h).symm
  change steinbergKPCocycle hc' ρ' n hn hA H c (B.leviEmbedding F g, B.leviEmbedding F h) =
    blockLeviCocycle B κ H c (g, h)
  rw [steinbergKPCocycle_eq_zero_mul_det]
  change σ (B.leviEmbedding F g, B.leviEmbedding F h) *
    determinantTwist H c (B.leviEmbedding F g, B.leviEmbedding F h) = _
  rw [h0]
  simp only [blockLeviCocycle_apply, torusPairing_apply, zpow_zero, mul_one, determinantTwist_apply,
    determinant_leviEmbedding_eq_prod B, mul_assoc]

/-- The block formula with the torus quotient comparisons supplied. -/
theorem blsBlockFormula : BLSBlockFormulaStatement.{u} := by
  intro F A _ _ s hs B hc hc' ρ ρ' n hn hA H c _ hskew hρ hρ' g h
  exact blsBlockFormula_of_finiteCoefficients hs B hc hc' ρ ρ' n hn hA H c hskew hρ hρ' g h

/-- The block formula supplies a comparison with cochain one for the
finite-coefficient Kazhdan–Patterson family. -/
noncomputable def blsBlockMapData_of_finiteCoefficients (hs : 0 < s) (B : BlockShape s)
    (hc : ∀ i, (typeASteinbergProjection (B.size i) F).ker ≤ Subgroup.center (TypeASteinbergGroup (B.size i) F))
    (hc' : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : ∀ i, (typeASteinbergProjection (B.size i) F).ker →* A)
    (ρ' : (typeASteinbergProjection s F).ker →* A)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hskew : ∀ x y, H x y * H y x = 1)
    (hρ : ∀ i α x y, ρ i (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hρ' : ∀ α x y, ρ' (typeASteinbergDefect α x y) = H⁻¹ x y) :
    NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => steinbergKPCocycle (hc i) (ρ i) n hn hA H 0) H c)
      ((steinbergKPCocycle hc' ρ' n hn hA H 0).pointwiseMul (determinantTwist H c))
      (MonoidHom.id A) (B.leviEmbedding F) where
  cochain := fun _ => 1
  equivariant _ _ := rfl
  compatible x y := by
    simp only [MonoidHom.id_apply, mul_one, smul_one, one_mul, CentralTwoCocycle.pointwiseMul_apply]
    rw [← steinbergKPCocycle_eq_zero_mul_det]
    exact (blsBlockFormula_of_finiteCoefficients hs B hc hc' ρ ρ' n hn hA H c hskew hρ hρ' x y).symm

end Langlands.KazhdanPatterson
