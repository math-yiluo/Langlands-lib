import Langlands.Endoscopy.Nonstandard.FullLeviUnitSum
import Langlands.Endoscopy.Nonstandard.FullLeviDiagram
import Langlands.Endoscopy.Weighted.UnweightedTransfer
import Langlands.Endoscopy.Weighted.ChartDiscriminant
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof

/-! # Factoring the discriminant out of the full Levi stable value -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted RootInduction CentralProjection LocalField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}
  {F : Type} [Field F]

/-- A full induced datum enumerates each ambient root once. -/
private theorem full_rootProduct {R : Node (Set.univ : Set D.I)} (A : InducedDatum σ R)
    (X : ToralPoint D (SeparableClosure F)) :
    ToralPoint.rootProduct (D := A.H) (X.comp A.restrict.e.toLinearMap) = X.rootProduct := by
  let := Fintype.ofFinite A.H.I
  let := Fintype.ofFinite D.I
  let f : A.H.I ≃ D.I := A.index.trans (Equiv.subtypeUnivEquiv fun i => by
    rw [FullLevi.node_univ R]
    trivial)
  refine Fintype.prod_equiv f _ _ fun i => ?_
  exact congrArg X (A.root i)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Convert a determinant in the ground field to the root-product convention. -/
private theorem sqrt_abs_rootProduct (X : ToralPoint D (SeparableClosure F)) {z : F}
    (hz : z ≠ 0) (hx : algebraMap F (SeparableClosure F) z = X.rootProduct) :
    Real.sqrt (residueNormalizedAbsoluteValue F z) = toralDiscriminantFactor X := by
  have hn := FML.ord_of_ne_zero F hz
  rw [toralDiscriminantFactor, ← hx, algebraicExtensionAddValuation_base_of_ord_eq F _ hn,
    WithTop.untopD_coe, residueNormalizedAbsoluteValue_of_ord_eq F hn,
    Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _), Int.cast_neg,
    ← div_eq_mul_one_div]

variable [Finite Γ] {π : UnramifiedQuotient F Γ} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

private theorem value_unweighted (hs : S = Set.univ) {C : LocalLevi π σ S}
    (U : LocalLieFamily C e) (b : RegularParameter π σ S) :
    (U.family.data b).value (U.family.measures b) (fun _ => 1) =
      (U.family.data b).unweightedValue (U.family.measures b) (fun _ => 1) := by
  subst S
  exact U.value_univ b _

private theorem full_discriminant {h : IsLevi D σ Set.univ} (U : StableLieFamily h π e)
    (b : RegularParameter π σ Set.univ) (X : ToralPoint D (SeparableClosure F))
    (C : U.Chart b X) (c : (U.data b (full h)).C) :
    lieDiscriminantFactor F ((U.data b (full h)).point c) = toralDiscriminantFactor X := by
  have hr := toralRegular_of_toralOrbit (U.parameter b (full h)) C.hx
  have hx := C.discriminant hr c
  exact sqrt_abs_rootProduct X ((map_ne_zero (algebraMap F (SeparableClosure F))).mp
    (hx.trans_ne hr.rootProduct_ne_zero)) (hx.trans (full_rootProduct _ X))

/-- Stabilization at the full subset reduces to the ordinary class sum
multiplied by the common absolute half discriminant. -/
theorem fullLeviUnitSum : FullLeviUnitSumStatement := by
  intro D Γ _ _ σ F _ _ _ _ π V _ _ _ e h U b X C
  have hs : (U.A (full h)).T = Set.univ :=
    Set.eq_univ_of_forall fun i => ((U.A (full h)).roots i).mpr (Set.mem_univ _)
  calc
    U.stable b = (U.data b (full h)).value (U.measures b (full h)) (fun _ => 1) :=
      (trivial h).tower.stable_leaf _ _
    _ = (U.data b (full h)).unweightedValue (U.measures b (full h)) (fun _ => 1) :=
      value_unweighted hs (U.Ui (full h)) (U.parameter b (full h))
    _ = _ := by
      unfold LieSumData.unweightedValue LieSumData.unitOrbitalSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [one_mul, full_discriminant U b X C c]

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
