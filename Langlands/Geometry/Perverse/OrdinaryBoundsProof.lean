import Langlands.Geometry.Perverse.OrdinaryBounds
import Langlands.Geometry.Perverse.GeometricDetectionProof
import WeilConjectures.ConstructibleSheaf.ProEtaleModule.IsoClosed
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Constructible

/-! # Ordinary truncation and the dimension bounds for the middle conditions -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject
open DerivedCategory.TStructure
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- Both ordinary truncations preserve bounded constructibility. -/
theorem ordinary_truncations (K : Db ℓ X) (n : ℤ) :
    ProEtale.boundedConstructible (coeff ℓ X) ((t.truncLE n).obj K.obj) ∧
    ProEtale.boundedConstructible (coeff ℓ X) ((t.truncGE n).obj K.obj) := by
  let P : ObjectProperty (Modules ℓ X) := ProEtale.IsConstructibleModuleObject (coeff ℓ X)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  have : P.ContainsZero :=
    ⟨0, isZero_zero _, ProEtale.isConstructibleModuleObject_of_isZero _ (isZero_zero _)⟩
  have hK : DerivedCategory.homologyProperty P K.obj := K.property.2
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := K.property.1
  exact ⟨⟨⟨⟨a, inferInstance⟩, ⟨n, inferInstance⟩⟩,
    DerivedCategory.homologyProperty_truncLE hK n⟩,
    ⟨⟨⟨n, inferInstance⟩, ⟨b, inferInstance⟩⟩, DerivedCategory.homologyProperty_truncGE hK n⟩⟩

/-- An ordinary upper bound lowered by a dimension bound implies the middle upper bound. -/
theorem le_of_ordinary (K : Db ℓ X) (n : ℤ) (d : ℕ) (hd : topologicalKrullDim X ≤ (d : ℕ∞))
    (hK : K.obj.IsLE (n - d)) : le ℓ X n K := by
  intro x i hi
  have hi' : i ≤ n - d := by
    by_contra! h
    exact hi ((fiber ℓ X x).map_isZero ((DerivedCategory.isLE_iff K.obj _).mp hK i h))
  exact ⟨by omega, (topologicalKrullDim_subspace_le X _).trans
    (hd.trans (Nat.cast_le.mpr (by omega)))⟩

variable [TopologicalSpace.NoetherianSpace X]

/-- Detect ordinary vanishing above the middle bound using all point fibres. -/
theorem ordinary_of_le (K : Db ℓ X) (n : ℤ) (hK : le ℓ X n K) : K.obj.IsLE n := by
  refine (DerivedCategory.isLE_iff K.obj _).mpr fun i hi ↦ ?_
  refine (isZero_iff_fibers ℓ _ (ordinary_constructible ℓ K i)).mpr fun x ↦ ?_
  by_contra hn
  exact hi.not_ge (hK x i hn).1

/-- The ordinary lower bound gives orthogonality to all middle test objects. -/
theorem ge_of_ordinary (K : Db ℓ X) (n : ℤ) (hK : K.obj.IsGE n) : ge ℓ X n K := by
  intro A hA f
  apply (ProEtale.boundedConstructible (coeff ℓ X)).ι.map_injective
  rw [Functor.map_zero]
  exact t.zero_of_isLE_of_isGE f.hom (n - 1) n (by omega) (ordinary_of_le ℓ A _ hA) hK

omit [TopologicalSpace.NoetherianSpace X] in
/-- Test the middle lower bound on the ordinary truncation just below `n - d`. -/
theorem ordinary_of_ge (K : Db ℓ X) (n : ℤ) (d : ℕ) (hd : topologicalKrullDim X ≤ (d : ℕ∞))
    (hK : ge ℓ X n K) : K.obj.IsGE (n - d) := by
  let m := n - (d : ℤ) - 1
  let A : Db ℓ X := ⟨_, (ordinary_truncations ℓ K m).1⟩
  have hA : le ℓ X (n - 1) A := le_of_ordinary ℓ A _ d hd (by
    rw [show n - 1 - (d : ℤ) = m by unfold m; omega]
    exact inferInstanceAs (t.IsLE ((t.truncLE m).obj K.obj) m))
  have hι : (t.truncLEι m).app K.obj = 0 :=
    congrArg (fun f : A ⟶ K ↦ f.hom) (hK A hA ⟨(t.truncLEι m).app K.obj⟩)
  apply (t.isGE_iff_isZero_truncLE_obj m _ (by unfold m; omega) K.obj).mpr
  rw [IsZero.iff_id_eq_zero]
  apply t.to_truncLE_obj_ext
  rw [Category.id_comp, zero_comp, hι]

/-- In dimension at most zero, the ordinary distinguished triangle realizes the middle cut. -/
theorem hasMiddleCut_of_dim_le_zero (hd : topologicalKrullDim X ≤ 0) (n : ℤ) :
    HasMiddleCut ℓ X n := by
  intro K
  let A : Db ℓ X := ⟨_, (ordinary_truncations ℓ K n).1⟩
  let B : Db ℓ X := ⟨_, (ordinary_truncations ℓ K (n + 1)).2⟩
  refine ⟨A, B, le_of_ordinary ℓ A n 0 (by simpa using hd) ?_, ge_of_ordinary ℓ B _ ?_,
    (t.truncLEι n).app K.obj, (t.truncGEπ (n + 1)).app K.obj,
    (t.truncGEδLE n (n + 1) rfl).app K.obj, t.triangleLEGE_distinguished n (n + 1) rfl K.obj⟩
  · rw [Nat.cast_zero, sub_zero]
    exact inferInstanceAs (t.IsLE ((t.truncLE n).obj K.obj) n)
  · exact inferInstanceAs (t.IsGE ((t.truncGE (n + 1)).obj K.obj) (n + 1))

theorem ordinaryBounds : OrdinaryBoundsStatement.{u} := by
  intro ℓ _ X _
  exact ⟨fun K n ↦ ⟨(ordinary_truncations ℓ K n).1, (ordinary_truncations ℓ K n).2,
    ordinary_of_le ℓ K n, ge_of_ordinary ℓ K n,
    fun d hd ↦ ⟨le_of_ordinary ℓ K n d hd, ordinary_of_ge ℓ K n d hd⟩⟩,
    hasMiddleCut_of_dim_le_zero ℓ⟩

end Langlands.Geometry.Perverse
