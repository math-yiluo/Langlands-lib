import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex

/-! # Individual block actions in the covered determinant-power Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))

local notation "BlockModel" => NormalizedTwoCocycle.Extension (blockLeviCocycle B κ H c)

/-- Inclusion of the whole twisted cover of one block into the block cocycle model. -/
def twistedBlockInclusion (i : Fin B.length) :
    (twistedBlockCocycle B κ H c i).Extension →* BlockModel where
  toFun x := ⟨x.left, leviBlockInclusion B i x.right⟩
  map_one' := NormalizedTwoCocycle.Extension.ext rfl (map_one _)
  map_mul' x y := by
    apply NormalizedTwoCocycle.Extension.ext
    · change x.left * y.left * twistedBlockCocycle B κ H c i (x.right, y.right) =
        x.left * y.left * blockLeviCocycle B κ H c
          (leviBlockInclusion B i x.right, leviBlockInclusion B i y.right)
      rw [blockLeviCocycle_single]
    · exact map_mul (leviBlockInclusion B i) x.right y.right

/-- The supplied full Levi comparison as a homomorphism to the actual covered Levi. -/
def coveredLeviComparisonHom : BlockModel →* leviPreimage B σ :=
  m.toMonoidHom.codRestrict _ (fun x => ⟨x.right, rfl⟩)

theorem coveredLeviComparisonHom_surjective :
    Function.Surjective (coveredLeviComparisonHom B σ κ H c m) := by
  intro x
  obtain ⟨g, hg⟩ := x.property
  refine ⟨⟨x.val.left / m.cochain g, g⟩, Subtype.ext (NormalizedTwoCocycle.Extension.ext ?_ hg)⟩
  exact div_mul_cancel _ _

/-- Inclusion of one twisted block cover into the actual covered Levi. -/
def coveredLeviBlockInclusion (i : Fin B.length) :
    (twistedBlockCocycle B κ H c i).Extension →* leviPreimage B σ :=
  (coveredLeviComparisonHom B σ κ H c m).comp (twistedBlockInclusion B κ H c i)

variable (e : ℕ) (hexp : ∀ a : A, a ^ e = 1) (hB : 0 < B.length)

/-- The image of one determinant-power factor in the central product agrees with its
inclusion into the actual covered Levi. -/
theorem coveredLeviPowerEquiv_projection_mulSingle (i : Fin B.length)
    (x : powerFactorPreimage B e κ H c i) :
    (coveredLeviPowerEquiv B e σ
      ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection (Pi.mulSingle i x))).val =
      coveredLeviBlockInclusion B σ κ H c m i x.val := by
  let t : ∀ j, powerFactorPreimage B e κ H c j := Pi.mulSingle i x
  have hr : (fun j => (t j).val.right) = leviBlockInclusion B i x.val.right := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [t, leviBlockInclusion, MonoidHom.mulSingle_apply]
    · simp [t, leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj]
  have hl : (∏ j, (t j).val.left) = x.val.left := by
    have ht : (fun j => (t j).val.left) = Pi.mulSingle i x.val.left := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [t]
      · simp [t, Pi.mulSingle_eq_of_ne hj]
    rw [ht, Fintype.prod_pi_mulSingle']
  apply Subtype.ext
  apply NormalizedTwoCocycle.Extension.ext
  · change (∏ j, (t j).val.left) * m.cochain (fun j => (t j).val.right) =
      x.val.left * m.cochain (leviBlockInclusion B i x.val.right)
    rw [hl, hr]
  · change B.leviEmbedding F (fun j => (t j).val.right) =
      B.leviEmbedding F (leviBlockInclusion B i x.val.right)
    rw [hr]

include hexp in
private theorem torusPairing_eq_one_of_powers (t s : Fin B.length → Fˣ)
    (ht : ∀ i, ∃ a, a ^ e = t i) :
    torusPairing H c t s = 1 ∧ torusPairing H c s t = 1 := by
  have hl (i : Fin B.length) (b : Fˣ) : H (t i) b = 1 := by
    obtain ⟨a, ha⟩ := ht i
    rw [← ha, map_pow, MonoidHom.pow_apply, hexp]
  have hr (i : Fin B.length) (b : Fˣ) : H b (t i) = 1 := by
    obtain ⟨a, ha⟩ := ht i
    rw [← ha, map_pow, hexp]
  have hlprod : H (∏ i, t i) (∏ i, s i) = 1 := by
    rw [map_prod H, MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one (fun i _ => hl i _)
  have hrprod : H (∏ i, s i) (∏ i, t i) = 1 := by
    rw [map_prod (H (∏ i, s i))]
    exact Finset.prod_eq_one (fun i _ => hr i _)
  constructor
  · rw [torusPairing_apply, hlprod, one_zpow, mul_one]
    exact Finset.prod_eq_one (fun ij _ => hl ij.1 _)
  · rw [torusPairing_apply, hrprod, one_zpow, mul_one]
    exact Finset.prod_eq_one (fun ij _ => hr ij.2 _)

include hexp in
private theorem commute_twistedBlockInclusion_of_trivial_block
    (i : Fin B.length) (x : BlockModel) (hx : x.right i = 1) (y : powerFactorPreimage B e κ H c i) :
    Commute x (twistedBlockInclusion B κ H c i y.val) := by
  let g := leviBlockInclusion B i y.val.right
  have hg (j : Fin B.length) : ∃ a : Fˣ, a ^ e = blockDeterminants B g j := by
    rw [show blockDeterminants B g = Pi.mulSingle i (determinant y.val.right) from
      blockDeterminants_leviBlockInclusion B i y.val.right]
    by_cases hj : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same]
      exact y.property
    · exact ⟨1, by simp [Pi.mulSingle_eq_of_ne hj]⟩
  have ht := torusPairing_eq_one_of_powers B H c e hexp (blockDeterminants B g)
    (blockDeterminants B x.right) hg
  have hd (j : Fin B.length) : x.right j = 1 ∨ g j = 1 := by
    by_cases hj : j = i
    · exact Or.inl (hj.symm ▸ hx)
    · exact Or.inr (by simp [g, leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj])
  have hl : blockLeviCocycle B κ H c (x.right, g) = 1 := by
    rw [blockLeviCocycle_apply, ht.2, mul_one, blockInternalCocycle_apply]
    exact Finset.prod_eq_one (fun j _ => (hd j).elim (fun h => by rw [h]; simp)
      (fun h => by rw [h]; simp))
  have hr : blockLeviCocycle B κ H c (g, x.right) = 1 := by
    rw [blockLeviCocycle_apply, ht.1, mul_one, blockInternalCocycle_apply]
    exact Finset.prod_eq_one (fun j _ => (hd j).elim (fun h => by rw [h]; simp)
      (fun h => by rw [h]; simp))
  change x * twistedBlockInclusion B κ H c i y.val = twistedBlockInclusion B κ H c i y.val * x
  apply NormalizedTwoCocycle.Extension.ext
  · change x.left * y.val.left * blockLeviCocycle B κ H c (x.right, g) =
      y.val.left * x.left * blockLeviCocycle B κ H c (g, x.right)
    simp [hl, hr, mul_comm x.left]
  · change x.right * g = g * x.right
    funext j
    change x.right j * g j = g j * x.right j
    rcases hd j with h | h <;> simp [h]

include hexp in
/-- On the determinant-power subgroup of a block, conjugation by a Levi element is
conjugation by a lift of that element's linear component in the block. -/
theorem exists_conjugate_coveredLeviBlockInclusion (i : Fin B.length) (x : leviPreimage B σ) :
    ∃ b : (twistedBlockCocycle B κ H c i).Extension,
      b.right = coveredLeviBlockProjection B σ x i ∧
      ∀ y : powerFactorPreimage B e κ H c i,
        x * coveredLeviBlockInclusion B σ κ H c m i y.val =
          coveredLeviBlockInclusion B σ κ H c m i (b * y.val * b⁻¹) * x := by
  let j := twistedBlockInclusion B κ H c i
  let f := coveredLeviComparisonHom B σ κ H c m
  obtain ⟨z, rfl⟩ := coveredLeviComparisonHom_surjective B σ κ H c m x
  let b : (twistedBlockCocycle B κ H c i).Extension := ⟨1, z.right i⟩
  let w := (j b)⁻¹ * z
  have hw : w.right i = 1 := by
    change ((leviBlockInclusion B i (z.right i)) i)⁻¹ * z.right i = 1
    simp [leviBlockInclusion, MonoidHom.mulSingle_apply]
  have hblock : z.right = coveredLeviBlockProjection B σ (f z) := by
    apply B.leviEmbedding_injective F
    exact (leviEmbedding_coveredLeviBlockProjection B σ (f z)).symm
  refine ⟨b, congrFun hblock i, fun y => ?_⟩
  have hc := commute_twistedBlockInclusion_of_trivial_block B κ H c e hexp i w hw y
  have hz : z = j b * w := by simp [w]
  have h : z * j y.val = j (b * y.val * b⁻¹) * z := by
    calc
      z * j y.val = j b * (w * j y.val) := by rw [← mul_assoc, ← hz]
      _ = j b * (j y.val * w) := congrArg (j b * ·) hc.eq
      _ = j (b * y.val * b⁻¹) * z := by
        rw [map_mul, map_mul, map_inv, hz]
        group
  change f z * f (j y.val) = f (j (b * y.val * b⁻¹)) * f z
  rw [← map_mul, ← map_mul, h]

end Langlands.KazhdanPatterson
