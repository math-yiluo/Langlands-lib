import Langlands.Representation.RealReductive.IdentityComponentCompactCartanFormula
import Langlands.Representation.RealReductive.LeviConnectedRealPoints
import Langlands.Representation.RealReductive.ParabolicCartanSum
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # The Cartan centralizer in a complex Levi -/

noncomputable section

set_option autoImplicit false

open Langlands.ComplexUnitZariskiClosure
open scoped TensorProduct

namespace Langlands.RealReductive

universe u v w

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "jˣ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom j))
local notation "b" => Module.Basis.baseChange ℂ (Module.finBasis ℝ A)

/-- A commutation equation on the real hull holds on its complex hull. -/
theorem RealReductiveGroup.complexHull_commute_of_hull_commute {a : A}
    (ha : ∀ v ∈ R.hull, Commute (v : A) a) {z : Bˣ} (hz : z ∈ R.complexHull) :
    Commute (z : B) (j a) := by
  let d : B →ₗ[ℂ] B := LinearMap.mulRight ℂ (j a) - LinearMap.mulLeft ℂ (j a)
  have hd (x : B) : d x = x * j a - j a * x := rfl
  have hzero : d (z : B) = 0 := by
    apply (b).equivFun.injective
    funext i
    let p := linearPolynomial b ((b).coord i ∘ₗ d)
    have hp : p ∈ vanishing b
        (((Subgroup.connectedComponentOfOne R.hull).map
          ((jˣ).comp R.hull.subtype) : Subgroup Bˣ) : Set Bˣ) := by
      apply (mem_vanishing b).2
      rintro _ ⟨v, _, rfl⟩
      have h := ((ha v.val v.property).map j).eq
      rw [eval_linearPolynomial]
      change (b).coord i (d (j (v.val : A))) = 0
      rw [hd, h, sub_self, map_zero]
    have h := hz p hp
    rw [eval_linearPolynomial] at h
    simpa [p, Module.Basis.coord_apply, Module.Basis.equivFun_apply] using h
  exact sub_eq_zero.mp (hd (z : B) ▸ hzero)

/-- Inclusion of real hulls induces inclusion of the complex hulls. -/
theorem RealReductiveGroup.complexHull_le_of_hull_le
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {S : RealReductiveGroup A H} (h : S.hull ≤ R.hull) : S.complexHull ≤ R.complexHull := by
  let f : S.hull →* R.hull := Subgroup.inclusion h
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  intro z hz p hp
  apply hz p
  apply (mem_vanishing b).2
  rintro _ ⟨v, hv, rfl⟩
  apply (mem_vanishing b).1 hp
  refine ⟨f v, ?_, rfl⟩
  change f v ∈ connectedComponent (1 : R.hull)
  simpa only [map_one] using hf.mapsTo_connectedComponent 1 hv

namespace ParabolicPair

variable (P : ParabolicPair R)

theorem complexLeviHull_le_complexHull : P.complexLeviHull ≤ R.complexHull :=
  RealReductiveGroup.complexHull_le_of_hull_le fun _ h => (P.mem_leviHull.mp h).1

/-- The complex full Levi centralizes the real split component. -/
theorem complexLeviHull_commute_split {z : Bˣ} (hz : z ∈ P.complexLeviHull) {a : A}
    (ha : a ∈ P.splitPart) : Commute (z : B) (j a) :=
  RealReductiveGroup.complexHull_commute_of_hull_commute
    (fun _ hv => (P.mem_leviHull.mp hv).2 a ha) hz

/-- The centralizer in the complex full Levi of a Lie subalgebra in the
identity component of the zero Levi. -/
def complexLeviCartanCentralizer
    (T : LieSubalgebra ℝ P.zeroLevi.identityComponent.lieAlgebra) : Subgroup Bˣ where
  carrier := {z | z ∈ P.complexLeviHull ∧
    ∀ X : T, Commute (z : B) (j ((X : P.zeroLevi.identityComponent.lieAlgebra) : A))}
  one_mem' := ⟨P.complexLeviHull.one_mem, fun _ => Commute.one_left _⟩
  mul_mem' hz hw :=
    ⟨P.complexLeviHull.mul_mem hz.1 hw.1, fun X => (hz.2 X).mul_left (hw.2 X)⟩
  inv_mem' hz := ⟨P.complexLeviHull.inv_mem hz.1, fun X => (hz.2 X).units_inv_left⟩

/-- For a compact Cartan of the identity component of the zero Levi, there is
an ambient Cartan whose centralizer inside the complex full Levi is the same. -/
theorem exists_cartan_with_complexLeviHull_centralizer
    {T : LieSubalgebra ℝ P.zeroLevi.identityComponent.lieAlgebra}
    (hT : P.zeroLevi.identityComponent.IsCompactCartan T) :
    ∃ H : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra H ∧
      ∀ z : Bˣ, z ∈ P.complexLeviCartanCentralizer T ↔ z ∈ P.complexLeviHull ∧
        ∀ X : H, Commute (z : B) (j ((X : R.lieAlgebra) : A)) := by
  let T' := P.zeroLevi.identityComponentSubalgebra T
  let eT := P.zeroLevi.identityComponentSubalgebraEquiv T
  have hT' : P.zeroLevi.IsCompactCartan T' :=
    P.zeroLevi.isCompactCartan_identityComponentSubalgebra T hT
  obtain ⟨H, e, hH, he⟩ :=
    P.exists_cartan_sum Langlands.RealReductive.zeroLeviLieAlgebra T' hT'.isThetaStableCartan
  have heT (X : T) : ((eT X : P.zeroLevi.lieAlgebra) : A) =
      ((X : P.zeroLevi.identityComponent.lieAlgebra) : A) :=
    P.zeroLevi.coe_identityComponentLieAlgebraEquiv X
  refine ⟨H, hH, fun z => ⟨fun ⟨hz, h⟩ => ⟨hz, ?_⟩, fun ⟨hz, h⟩ => ⟨hz, ?_⟩⟩⟩
  · intro X
    obtain ⟨⟨a, Y⟩, rfl⟩ := e.surjective X
    obtain ⟨Z, rfl⟩ := eT.surjective Y
    rw [he, map_add, heT]
    exact (P.complexLeviHull_commute_split hz a.property).add_right (h Z)
  · intro X
    simpa only [he, ZeroMemClass.coe_zero, zero_add, heT] using h (e (0, eT X))

end ParabolicPair

end Langlands.RealReductive
