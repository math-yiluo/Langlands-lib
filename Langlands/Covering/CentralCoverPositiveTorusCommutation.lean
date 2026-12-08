import Langlands.Covering.CentralCoverPowerSplitting

/-! # Commutation of lifts of positive torus points -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus

/-- If the image of the intrinsic positive subgroup of a split torus commutes
with a base point, then every lift of every point in that image commutes with
every lift of that base point. -/
def PositiveTorusLiftCommutationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
    IsSplitTorus T.toGrp →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G), IsFiniteCentralCovering π →
    ∀ g : E, (∀ x : intrinsicSubgroup F T, Commute (map F T.toGrp G i x) (π g)) →
    ∀ (x : intrinsicSubgroup F T) (b : E), π b = map F T.toGrp G i x → Commute b g

theorem positiveTorusLiftCommutation : PositiveTorusLiftCommutationStatement.{u, v} := by
  intro F _ _ G _ T i hT E _ _ _ π hπ g hcomm x b hb
  obtain ⟨s, ⟨hs, hsπ⟩, huniq⟩ := positiveRealTorusLift F G T i hT E π hπ
  let t := (MulAut.conj g).toMonoidHom.comp s
  have ht : Continuous t :=
    ((continuous_const.mul hs).mul continuous_const : Continuous fun y => g * s y * g⁻¹)
  have htπ (y : intrinsicSubgroup F T) : π (t y) = map F T.toGrp G i y := by
    change π (g * s y * g⁻¹) = _
    rw [map_mul, map_mul, map_inv, hsπ, ← (hcomm y).eq, mul_inv_cancel_right]
  have hts : t = s := huniq t ⟨ht, htπ⟩
  have heq : g * s x * g⁻¹ = s x := DFunLike.congr_fun hts x
  have hscomm : Commute (s x) g := (eq_mul_of_mul_inv_eq heq).symm
  have hker : b * (s x)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hb, hsπ, mul_inv_cancel]
  have hkcomm := Subgroup.mem_center_iff.mp (hπ.ker_le_center hker) g
  show b * g = g * b
  calc
    b * g = (b * (s x)⁻¹) * (s x * g) := by group
    _ = (b * (s x)⁻¹) * (g * s x) := by rw [hscomm.eq]
    _ = g * (b * (s x)⁻¹) * s x := by rw [← mul_assoc, ← hkcomm]
    _ = g * b := by group

end Langlands.Covering.CentralCover
