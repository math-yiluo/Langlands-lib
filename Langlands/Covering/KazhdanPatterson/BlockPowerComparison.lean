import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension
import Langlands.Covering.KazhdanPatterson.TypeASteinberg
import Mathlib.Data.Finset.NoncommProd

/-! # Independence of the comparison cochain on the determinant-power Levi -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))

/-- The pointwise ratio of two Levi comparison cochains is a character. -/
def comparisonCochainRatio : B.Levi F →* A where
  toFun g := m.cochain g / m'.cochain g
  map_one' := by simp
  map_mul' g h := by
    have hm := m.compatible g h
    have hm' := m'.compatible g h
    change blockLeviCocycle B κ H c (g, h) * m.cochain (g * h) =
      m.cochain g * m.cochain h * σ (B.leviEmbedding F g, B.leviEmbedding F h) at hm
    change blockLeviCocycle B κ H c (g, h) * m'.cochain (g * h) =
      m'.cochain g * m'.cochain h * σ (B.leviEmbedding F g, B.leviEmbedding F h) at hm'
    change m.cochain (g * h) / m'.cochain (g * h) =
      (m.cochain g / m'.cochain g) * (m.cochain h / m'.cochain h)
    rw [div_mul_div_comm]
    calc
      _ = (blockLeviCocycle B κ H c (g, h) * m.cochain (g * h)) /
          (blockLeviCocycle B κ H c (g, h) * m'.cochain (g * h)) := by simp
      _ = _ := by rw [hm, hm', mul_div_mul_right_eq_div]

variable (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)

include he hexp

private theorem character_apply_toGL (s : ℕ) (χ : GeneralLinear (s + 1) F →* A)
    (g : Matrix.SpecialLinearGroup (Fin (s + 1)) F) :
    χ (Matrix.SpecialLinearGroup.toGL g) = 1 := by
  let q := Matrix.SpecialLinearGroup.toGL.comp (typeASteinbergProjection s F)
  have hχ : χ.comp q = 1 := by
    apply SteinbergGroup.hom_ext
    intro α t
    let x := Multiplicative.ofAdd ((e : F)⁻¹ * t)
    have hx : x ^ e = Multiplicative.ofAdd t := by
      change Multiplicative.ofAdd (e • ((e : F)⁻¹ * t)) = _
      rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
    change χ (q (typeASteinbergRootHom α (Multiplicative.ofAdd t))) = 1
    rw [← hx, map_pow, map_pow, map_pow, hexp]
  obtain ⟨y, rfl⟩ := typeASteinbergProjection_surjective s F g
  exact DFunLike.congr_fun hχ y

private theorem character_eq_one_on_determinantPower (s : ℕ) (hs : 0 < s)
    (χ : GeneralLinear s F →* A) (g : determinantPowerSubgroup e s F) : χ g.val = 1 := by
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨a, ha⟩ := (mem_determinantPowerSubgroup e _ _).mp g.property
    let d : GeneralLinear (s + 1) F := diagonalUnits (Pi.mulSingle 0 a)
    have hd : determinant d = a := by
      rw [show d = diagonalUnits (Pi.mulSingle 0 a) from rfl, determinant_diagonalUnits,
        diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']
    have hk : g.val * (d ^ e)⁻¹ ∈ (determinant (n := s + 1) (R := F)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hd, ← ha, mul_inv_cancel]
    rw [← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det] at hk
    obtain ⟨k, hk⟩ := hk
    have h := character_apply_toGL e he hexp s χ k
    rw [hk, map_mul, map_inv, map_pow, hexp, inv_one, mul_one] at h
    exact h

/-- Characters of exponent dividing `e` are trivial on the blockwise determinant-power subgroup. -/
theorem blockPowerInclusion_character_eq_one (χ : B.Levi F →* A) :
    χ.comp (blockPowerInclusion B e) = 1 := by
  apply MonoidHom.pi_ext
  intro i g
  rw [MonoidHom.comp_apply, MonoidHom.one_apply]
  have hsingle : blockPowerInclusion B e (Pi.mulSingle i g) = leviBlockInclusion B i g.val := by
    funext j
    change ((Pi.mulSingle i g : BlockPowerLevi B e F) j).val =
      (Pi.mulSingle i g.val : B.Levi F) j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.mulSingle_eq_of_ne h]
  rw [hsingle]
  exact character_eq_one_on_determinantPower e he hexp (B.size i) (B.positive i)
    (χ.comp (leviBlockInclusion B i)) g

/-- The comparison cochains coincide on the determinant-power Levi. -/
theorem comparisonCochain_eq_on_blockPower (g : BlockPowerLevi B e F) :
    m.cochain (blockPowerInclusion B e g) = m'.cochain (blockPowerInclusion B e g) :=
  div_eq_one.mp (DFunLike.congr_fun
    (blockPowerInclusion_character_eq_one B e he hexp (comparisonCochainRatio B σ κ H c m m')) g)

/-- The map data on the determinant-power Levi are independent of the comparison. -/
theorem restrictedBlockPowerMapData_eq :
    restrictedBlockPowerMapData B e σ κ H c m = restrictedBlockPowerMapData B e σ κ H c m' := by
  have h : (restrictedBlockPowerMapData B e σ κ H c m).cochain =
      (restrictedBlockPowerMapData B e σ κ H c m').cochain :=
    funext (comparisonCochain_eq_on_blockPower B σ κ H c m m' e he hexp)
  generalize restrictedBlockPowerMapData B e σ κ H c m = d at h ⊢
  generalize restrictedBlockPowerMapData B e σ κ H c m' = d' at h ⊢
  cases d
  cases d'
  cases h
  rfl

/-- The equivalence with the actual preimage in the ambient cover is independent of the comparison. -/
theorem blockPowerAmbientEquiv_eq :
    blockPowerAmbientEquiv B e σ κ H c m = blockPowerAmbientEquiv B e σ κ H c m' := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  change (restrictedBlockPowerMapData B e σ κ H c m).toMonoidHom g =
    (restrictedBlockPowerMapData B e σ κ H c m').toMonoidHom g
  rw [restrictedBlockPowerMapData_eq B σ κ H c m m' e he hexp]

/-- The product projection on the actual covered determinant-power Levi is independent of the comparison. -/
theorem localAmbientPowerPresentation_eq (hB : 0 < B.length) :
    localAmbientPowerPresentation B e κ H c σ m hexp hB =
      localAmbientPowerPresentation B e κ H c σ m' hexp hB := by
  have h : (localAmbientPowerPresentation B e κ H c σ m hexp hB).projection =
      (localAmbientPowerPresentation B e κ H c σ m' hexp hB).projection := by
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun (blockPowerAmbientEquiv_eq B σ κ H c m m' e he hexp) _
  generalize localAmbientPowerPresentation B e κ H c σ m hexp hB = p at h ⊢
  generalize localAmbientPowerPresentation B e κ H c σ m' hexp hB = p' at h ⊢
  cases p
  cases p'
  cases h
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

/-- The tensor of the determinant-power block actions is independent of the comparison cochain. -/
theorem coveredLeviPowerTensor_eq :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
      fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    ∀ V : ∀ i, GenuineSmoothRep.{uA, max uF uA, uV} (powerFactorCoefficientInclusion B e κ H c i) ε,
      coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V =
        coveredLeviPowerTensor B e σ he D ε κ H c m' hexp Dᵢ hB V := by
  intro V
  unfold coveredLeviPowerTensor localAmbientPowerTensor
  congr 2
  exact localAmbientPowerPresentation_eq B σ κ H c m m' e he hexp hB

end Langlands.KazhdanPatterson
