import Langlands.Global.SimilitudeCofiniteOrderTransport
import Langlands.Global.SimilitudeLocalNormMultiplierProduct
import Langlands.Global.SimilitudeCongruenceLocal
import Langlands.Shimura.Unitary.HarrisInnerFormLevels

/-! # Norm-multiplier images of completed order subgroups -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped Pointwise TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints Langlands.Global
  Langlands.Global.FiniteAlgebraAdelicCoordinates

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)

/-- The point equivalence induced by an intertwining local conjugation. -/
def cofiniteHermitianTwistPointsEquiv (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a) (v : V)
    (he : ∀ x, σ.cofiniteHermitianTwistIntertwiner hσ a ha v
        ((σ.hermitianTwist a ha).baseChange (K v) x) =
      σ.baseChange (K v) (σ.cofiniteHermitianTwistIntertwiner hσ a ha v x)) :
    (σ.hermitianTwist a ha).Points (K v) ≃ₜ* σ.Points (K v) :=
  pointsHomeomorphOfEquiv (σ.hermitianTwist a ha) σ
    (σ.cofiniteHermitianTwistIntertwiner hσ a ha v) he

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The intertwining conjugation preserves the relative reduced norm and the multiplier. -/
theorem rationalNormMultiplierMap_cofiniteHermitianTwistPointsEquiv
    (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a) (v : V)
    (he : ∀ x, σ.cofiniteHermitianTwistIntertwiner hσ a ha v
        ((σ.hermitianTwist a ha).baseChange (K v) x) =
      σ.baseChange (K v) (σ.cofiniteHermitianTwistIntertwiner hσ a ha v x))
    (g : (σ.hermitianTwist a ha).Points (K v)) :
    σ.rationalNormMultiplierMap hσ (K v) (σ.cofiniteHermitianTwistPointsEquiv hσ a ha v he g) =
      σ.rationalTwistNormMultiplierMap hσ (K v) a ha g := by
  let e := σ.cofiniteHermitianTwistIntertwiner hσ a ha v
  let τ := σ.hermitianTwist a ha
  let E := σ.cofiniteHermitianTwistPointsEquiv hσ a ha v he
  let u := Units.map (evalTensor v).toMonoidHom (σ.cofiniteHermitianTwistFactor hσ a ha)
  have hu : (E g).1.1 = u * g.1.1 * u⁻¹ := by
    apply Units.ext
    change (↑(pointsHomeomorphOfEquiv τ σ e he g).1.1 : Bv v) = _
    rw [pointsHomeomorphOfEquiv_unit]
    rfl
  apply Subtype.ext
  apply Prod.ext
  · let : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
    let := σ.rationalFixedCenterRatTower
    let := σ.rationalFixedCenterTower
    let N := (relativeNorm σ.rationalFixedCenter (RationalCenter B) B _).comp
      (Units.map (tensorEquiv ℚ σ.rationalFixedCenter B (K v)).toRingHom.toMonoidHom)
    change N (E g).1.1 = N g.1.1
    rw [hu, _root_.map_mul, _root_.map_mul, _root_.map_inv, mul_right_comm (N u) (N g.1.1),
      mul_inv_cancel, one_mul]
  · exact pointsHomeomorphOfEquiv_multiplier τ σ e he g

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An order-preserving intertwiner preserves the completed order level-one condition. -/
theorem cofiniteHermitianTwistPointsEquiv_mem_order_one
    (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a) (v : V)
    (he : ∀ x, σ.cofiniteHermitianTwistIntertwiner hσ a ha v
        ((σ.hermitianTwist a ha).baseChange (K v) x) =
      σ.baseChange (K v) (σ.cofiniteHermitianTwistIntertwiner hσ a ha v x))
    (Λ : Subring B) (hΛ : ∀ x, σ.cofiniteHermitianTwistIntertwiner hσ a ha v x ∈
        localCompletedOrder Λ v ↔ x ∈ localCompletedOrder Λ v)
    (g : (σ.hermitianTwist a ha).Points (K v)) :
    σ.cofiniteHermitianTwistPointsEquiv hσ a ha v he g ∈
        (σ.baseChange (K v)).orderCongruenceSubgroup (localCompletedOrder Λ v) 1 ↔
      g ∈ ((σ.hermitianTwist a ha).baseChange (K v)).orderCongruenceSubgroup
        (localCompletedOrder Λ v) 1 := by
  let e := σ.cofiniteHermitianTwistIntertwiner hσ a ha v
  let τ := σ.hermitianTwist a ha
  let E := σ.cofiniteHermitianTwistPointsEquiv hσ a ha v he
  have hsub (x : τ.Points (K v)) :
      ((σ.baseChange (K v)).underlyingUnit (E x) : Bv v) - 1 =
        e (((τ.baseChange (K v)).underlyingUnit x : Bv v) - 1) := by
    rw [_root_.map_sub, _root_.map_one]
    rfl
  change E g ∈ _ ↔ g ∈ _
  rw [mem_orderCongruenceSubgroup, mem_orderCongruenceSubgroup, ← _root_.map_inv E g, hsub, hsub]
  simp only [Nat.cast_one, one_smul, SetLike.mem_coe]
  exact and_congr (hΛ _) (hΛ _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The norm-multiplier images of the two completed order level-one subgroups
agree at almost every finite place. -/
theorem eventually_rationalNormMultiplierMap_image_localCompletedOrder_one
    (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
    (a : Bˣ) (ha : σ (a : B) = a)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∀ᶠ v : V in cofinite,
      σ.rationalNormMultiplierMap hσ (K v) ''
        ((σ.baseChange (K v)).orderCongruenceSubgroup (localCompletedOrder Λ v) 1 : Set _) =
      σ.rationalTwistNormMultiplierMap hσ (K v) a ha ''
        (((σ.hermitianTwist a ha).baseChange (K v)).orderCongruenceSubgroup
          (localCompletedOrder Λ v) 1 : Set _) := by
  filter_upwards [σ.cofiniteHermitianTwistIntertwiner_eventually hσ a ha Λ hfg hspan] with v hv
  let τ := σ.hermitianTwist a ha
  let E := σ.cofiniteHermitianTwistPointsEquiv hσ a ha v hv.1
  let O := localCompletedOrder Λ v
  have hmem (g : τ.Points (K v)) :
      E g ∈ (σ.baseChange (K v)).orderCongruenceSubgroup O 1 ↔
        g ∈ (τ.baseChange (K v)).orderCongruenceSubgroup O 1 :=
    σ.cofiniteHermitianTwistPointsEquiv_mem_order_one hσ a ha v hv.1 Λ hv.2 g
  have hnorm (g : τ.Points (K v)) :
      σ.rationalNormMultiplierMap hσ (K v) (E g) =
        σ.rationalTwistNormMultiplierMap hσ (K v) a ha g :=
    σ.rationalNormMultiplierMap_cofiniteHermitianTwistPointsEquiv hσ a ha v hv.1 g
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨g, rfl⟩ := E.surjective x
    exact ⟨g, (hmem g).mp hx, (hnorm g).symm.trans hxy⟩
  · rintro ⟨g, hg, hgy⟩
    exact ⟨E g, (hmem g).mpr hg, (hnorm g).trans hgy⟩

end Langlands.Shimura.AlgebraInvolution
