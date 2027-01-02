import Langlands.Endoscopy.Weighted.ComponentMonodromy
import Langlands.Endoscopy.Weighted.CurveOrbitCoordinates

/-! # Arithmetic sum of the indices of ordinary orbits on a curve -/

noncomputable section
universe u t w
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted
open ToralMonodromy GroupTheory Nonstandard

variable {D : BasedDatum} {W V : Type*} [Group W] [Group V]
    {m : W →* D.datum.Aut} {ρ : V →* D.datum.Aut}

namespace LangSubgroup.IndexedOrbits
variable {G J : Type u} [Group G] [CommGroup J] {S : LangSubgroup G}
    {I : Type t} {Y : Type w} [AddCommGroup Y] (O : S.IndexedOrbits J I Y)
    {C : Type*} [CommGroup C] {σ : C ≃* C}
    (P : ComponentMonodromy m ρ σ) (branch : J → C)

/-- A local comparison on cocharacter representatives. The comparison
on twists is required to have the chart normalization only on defects. -/
structure BranchClasses where
  index : TwistCoinvariants O.action ≃* Multiplicative Y
  defect : ∀ i, index (twistClass O.action (O.orbits.twist i)) =
    (Multiplicative.ofAdd (O.value i))⁻¹
  restrict : D.Y →+ Y
  onto : Function.Surjective restrict
  generator : ∀ y, ∃ a : J, index (twistClass O.action a) = Multiplicative.ofAdd (restrict y) ∧
    branch a = (P.component y).toMul

namespace BranchClasses
variable {O P branch} (L : O.BranchClasses P branch)

/-- On orbit indices, the representative given by the cocharacter chart
can also be used with the original orbit comparison. -/
theorem representative (i : I) (y : D.Y) (hy : L.restrict y = O.value i) :
    ∃ a : J, (O.compare (twistClass O.action a)).toAdd = O.value i ∧
      branch a = (P.component y).toMul := by
  obtain ⟨a, ha, hb⟩ := L.generator y
  refine ⟨a, ?_, hb⟩
  have he : twistClass O.action a = (twistClass O.action (O.orbits.twist i))⁻¹ := by
    apply L.index.injective
    rw [map_inv, L.defect, inv_inv, ha, hy]
  rw [he, map_inv, O.sign, inv_inv]
  rfl

end BranchClasses
end LangSubgroup.IndexedOrbits

namespace CurveFrame.OrbitCoordinates
open FrameDiagram CyclicTwists LangSubgroup LangSubgroup.IndexedOrbits
open OrbitFamily.GeometricQuotient GroupScheme.GaloisPoint
variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] {δ : ∀ x : Places X, Coordinate X x.val}
  {n : Places X → ℕ} {B : ∀ x, BranchChoice X x (n x)} {H : CommGroupScheme X.left}
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  {O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i)}
  [IsAffineHom H.X.hom] (T : OrbitCoordinates X δ B H O)
  [IsSeparated X.hom] [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  [Smooth H.X.hom] [GeometricallyConnected H.X.hom]
  (Q : UnframedPicardRepresentation X H)
  (ht : IsTorus ((baseChange (generic X).hom).obj
    (familyGroup X H.toGrp (GeometricPicard.test k))))

attribute [local instance] UnframedPicardRepresentation.smooth
private local instance curveSmooth : Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom :=
  DynamicBaseSmoothConnected.smooth_baseChange (family X (GeometricPicard.test k)).hom

local notation "U₀" => fun x => IndexedOrbits.cycle (O x) (n x)
local notation "R₀" => IndexedOrbits.family (fun x => IndexedOrbits.cycle (O x) (n x))

/-- Component of a single modification on the distinguished geometric branch. -/
def branchComponent (x : Places X) (a : J x) : componentGroup k Q.group :=
  componentProjection k Q.group ((T.presentation Q ht).project ((R₀).single x (first (n x) a)))

variable (P : ComponentMonodromy m ρ (onComponents k Q.group))

theorem contribution_value (x : Places X)
    (L : (O x).BranchClasses P (T.branchComponent Q ht x))
    (push : Y x →+ Classes m) (hp : ∀ y, push (L.restrict y) = project m y)
    (i : I x) :
    P.equiv (T.contribution Q ht x ((O x).value i)) = push ((O x).value i) := by
  obtain ⟨y, hy⟩ := L.onto ((O x).value i)
  obtain ⟨a, ha, hb⟩ := L.representative i y hy
  rw [← hy, hp, hy, ← ha, T.contribution_first]
  change P.equiv (Additive.ofMul (twistClass (onComponents k Q.group)
    (T.branchComponent Q ht x a))) = _
  rw [hb, P.equiv_component]

/-- The principal coset test in arithmetic cocharacter coinvariants. -/
theorem matching_arithmetic_sum (L : ∀ x, (O x).BranchClasses P (T.branchComponent Q ht x))
    (push : ∀ x, Y x →+ Classes m) (hp : ∀ x y, push x ((L x).restrict y) = project m y)
    (c : (R₀).Members) (Z : Finset (Places X))
    (hout : ∀ i, i ∉ Z → (O i).value (c.val i) = 0) (j : (R₀).center) :
    (R₀).parameter c / (IndexedOrbits.frobenius U₀ j)⁻¹ ∈
      principal X δ T.coordinates ⊔
        (MonoidHom.id (R₀).center / IndexedOrbits.frobenius U₀).range ↔
    ∑ i ∈ Z, push i ((O i).value (c.val i)) =
      P.equiv (Additive.ofMul ((T.presentation Q ht).obstruction j)) := by
  rw [T.matching Q ht c Z hout j, ← P.equiv.injective.eq_iff, map_sum]
  have he : ∑ i ∈ Z, P.equiv (T.contribution Q ht i ((O i).value (c.val i))) =
      ∑ i ∈ Z, push i ((O i).value (c.val i)) :=
    Finset.sum_congr rfl fun x _ => T.contribution_value Q ht P x (L x) (push x) (hp x) (c.val x)
  rw [he]

end CurveFrame.OrbitCoordinates
end Langlands.Endoscopy.Weighted
