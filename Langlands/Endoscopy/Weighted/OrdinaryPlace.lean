import Langlands.Endoscopy.Weighted.CompletedIndexedOrbits
import Langlands.Endoscopy.Weighted.CompletedLoopExtension

/-! # Completed ordinary orbits and their geometric branch -/

noncomputable section
universe u v w a b c
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open ValuativeRel
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted
open GeometricLie LocalDuality GroupTheory Ngo.Counting Nonstandard Representation
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
open SimultaneousTransfer LocalLieFamily CompletedLoops
open scoped RationalLie GeometricLie ENNReal

/-- Local data varying with a place, including the chart used for the ordinary
indices and the lift used to form the completed Frobenius. -/
structure OrdinaryPlace (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  Γ : Type v
  [group : Group Γ]
  [finite : Finite Γ]
  D : BasedDatum.{a,b,c}
  π : UnramifiedQuotient F Γ
  ρ : Γ →* D.datum.Aut
  S : Set D.I
  C : LocalLevi π ρ S
  V : Type w
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  e : V ≃ₗ[ℝ] RealCocharacters D
  U : LocalLieFamily C e
  b : RegularParameter π ρ S
  X : ToralPoint D (SeparableClosure F)
  chart : U.OrdinaryChart b X
  Fr : Gal(SeparableClosure F/F)
  geometric : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
    Galois.FiniteField.geometricFrobenius 𝓀[F]

namespace OrdinaryPlace
attribute [instance] group finite normed inner fd
section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (P : OrdinaryPlace F)

abbrev ambient := rationalPoints (baseChanged F (CompletedField F) P.C.G)
abbrev center := upperPoints (CompletedField F) P.chart.T
abbrev cell := P.U.OrbitCell P.b
abbrev lattice := (torusAction F (SeparableClosure F) P.chart.T).Coinvariants

private local instance : Smooth P.C.B.group.X.hom := P.C.smooth
private local instance : ConnectedSpace (integralSpecialFibre F P.C.B.group).X.left :=
  P.C.special.connectedSpace

/-- Completed ambient integral group with its geometric Frobenius. -/
abbrev subgroup : LangSubgroup P.ambient := LangSubgroup.completed P.C.B P.Fr P.geometric

/-- The ordinary orbit list at one place, before taking the cyclic product. -/
abbrev orbits : P.subgroup.IndexedOrbits P.center P.cell P.lattice :=
  P.chart.indexedOrbits P.Fr P.geometric

theorem action_eq (x : P.center) :
    P.orbits.action x = rationalConjugate F (CompletedField F) P.chart.T.toGrp
      (completedFieldAut F (P.Fr.restrictNormal (inertiaFixedField F))) x := rfl

theorem integral_iff (x : P.center) :
    P.orbits.orbits.embed x ∈ P.subgroup.integral ↔
      rationalPoints.map ((baseChange (baseMap F (CompletedField F))).map P.chart.ambient) x ∈
        (P.C.B.baseChangeValued (CompletedField F)).integralPoints := Iff.rfl
end

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension

variable {K : Type u} [Field K] [Finite K] (P : OrdinaryPlace (LaurentSeries K))
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
  (i : P.chart.T.toGrp ≅ (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

/-- Existence of a compatible universally closed map into the ambient model. -/
def ExtendsToModel : Prop :=
  ∃ j : G.X.left ⟶ P.C.B.group.X.left, UniversallyClosed j ∧
    intoModel i ≫ j = P.chart.ambient.hom.hom.left ≫ intoModel P.C.B.genericIso.symm

/-- Laurent coordinates for the completed centralizer of the chosen orbit. -/
def point : P.center ≃* (Loop.loop G).obj (CommAlgCat.of K Ω) :=
  branchPoints K Ω i (exists_expansion K Ω i).choose

theorem point_action (x : P.center) :
    (Loop.loop G).map (CyclicDisc.residueFrob K Ω) (P.point i Ω x) =
      P.point i Ω (P.orbits.action x) :=
  ((exists_expansion K Ω i).choose_spec.2 P.Fr P.geometric x).symm

theorem point_integral (h : P.ExtendsToModel i) (x : P.center) :
    P.orbits.orbits.embed x ∈ P.subgroup.integral ↔
      P.point i Ω x ∈ Loop.integral G (CommAlgCat.of K Ω) := by
  obtain ⟨j, hj, hc⟩ := h
  exact (P.integral_iff x).trans (branchPoints_integral K Ω P.C.B i P.chart.ambient j hc
    (exists_expansion K Ω i).choose (exists_expansion K Ω i).choose_spec.1 x)

theorem point_extend (x : rationalPoints P.chart.T.toGrp) :
    (P.point i Ω (rationalExtend (LaurentSeries K) (CompletedField (LaurentSeries K))
      P.chart.T.toGrp x)).left =
      Spec.algebraMap (LaurentSeries K) (LaurentSeries Ω) ≫ x.left ≫ intoModel i :=
  branchPoints_extend K Ω i (exists_expansion K Ω i).choose x

end OrdinaryPlace
end Langlands.Endoscopy.Weighted
