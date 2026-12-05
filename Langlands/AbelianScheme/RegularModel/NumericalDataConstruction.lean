import Langlands.AbelianScheme.RegularModel.ModelComponentIntersections
import Langlands.AbelianScheme.RegularModel.ModelComponentMultidegree
import Langlands.AbelianScheme.RegularModel.NoMinusOneComponentStatement
import Langlands.AbelianScheme.RegularModel.PointedNumericalComponent

/-! # Constructing the numerical type of the closed fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped BigOperators AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

/-- The actual closed-fibre components, component genera and intersection
numbers form a numerical type. The pointed component can be chosen with
multiplicity and constant-field degree one. -/
theorem exists_regularModelNumericalData
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i) :
    ∃ D : RegularModelNumericalData x,
      (∃ s : Spec (.of K) ⟶ C, s ≫ c = 𝟙 _) →
        ∃ j, D.type.multiplicity j = 1 ∧ D.type.constantDegree j = 1 := by
  classical
  let Y := modelClosedFibre x
  let : IsProper x := hmodel.2.1
  let : GeometricallyConnected x := regularProperModel_geometricallyConnected c x i hc hmodel
  let : GeometricallyConnected (modelClosedFibreHom x) := inferInstanceAs (GeometricallyConnected
    (pullback.snd x (Spec.algebraMap R (IsLocalRing.ResidueField R))))
  let : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton (modelClosedFibreHom x)
  let V := ModelComponentIndex x
  let : Finite V := finite_modelComponentIndex x
  let : Fintype V := Fintype.ofFinite _
  let n := Nat.card V
  let e : Fin n ≃ V := (Finite.equivFin V).symm
  obtain ⟨m, _, hm⟩ := modelClosedFibre_factorization c x i hc hmodel
  choose g hg using exists_mul_modelComponentConstantDegree x
  let a : Matrix (Fin n) (Fin n) ℤ := fun s t ↦ modelComponentIntersection x (e s) (e t)
  have hI := isInvertible_modelComponent_ker c x i hc hmodel
  have hD (s : ModelComponentIndex x) : topologicalKrullDim (modelComponent x s) ≤ 1 :=
    (topologicalKrullDim_modelComponent c x i hc hmodel s).le
  have hA : a.IsSymm := Matrix.IsSymm.ext (fun s t ↦ by
    by_cases h : s = t
    · subst t
      rfl
    · exact modelComponentIntersection_symm x (e t) (e s) (e.injective.ne (Ne.symm h))
        (hI _) (hI _) (hD _) (hD _))
  let T : NumericalType :=
    { n := n
      multiplicity := fun s ↦ (m (e s) : ℤ)
      intersection := a
      constantDegree := fun s ↦ (modelComponentConstantDegree x (e s) : ℤ)
      componentGenus := fun s ↦ g (e s)
      multiplicity_pos := fun s ↦ by exact_mod_cast (hm (e s)).1
      constantDegree_pos := fun s ↦ by exact_mod_cast modelComponentConstantDegree_pos x (e s)
      symmetric := hA
      offDiagonal_nonneg := fun s t hst ↦ modelComponentIntersection_nonneg x (e s) (e t)
        (e.injective.ne hst) (hI _) (hD _)
      connected := connected_intersectionGraph_of_modelComponents x e hI hD hA
      mulVec_multiplicity := by
        funext s
        change (∑ t, a s t * (m (e t) : ℤ)) = 0
        have h := sum_modelComponentIntersection_mul_multiplicity_eq_zero c x i hc hmodel e (e s)
        have hlen (t : ModelComponentIndex x) := (hm t).2
        simpa only [a, hlen, ENat.toNat_natCast] using h
      constantDegree_dvd := fun s t ↦ modelComponentConstantDegree_dvd_degree x (e s) _ }
  let D : RegularModelNumericalData x :=
    { type := T
      components := e
      ideal_invertible := fun s ↦ hI (e s)
      multiplicity_eq := fun s ↦ by simpa [T] using (hm (e s)).2
      constantDegree_eq := fun _ ↦ rfl
      componentGenus_eq := fun s ↦ by simpa [T] using hg (e s)
      intersection_eq := fun _ _ ↦ rfl }
  refine ⟨D, fun hpoint ↦ ?_⟩
  obtain ⟨s, hs, hw⟩ := exists_multiplicity_one_component_of_point c x i hmodel hpoint
  have hms : m s = 1 := ENat.natCast_inj.mp ((hm s).2.symm.trans hs)
  exact ⟨e.symm s, by simp [D, T, hms], by simp [D, T, hw]⟩

/-- The numerical exclusion of exceptional curves yields minimality of the
numerical type of any relatively minimal model. -/
theorem numericalData_isMinimal_of_noMinusOneComponent
    (hEx : MinimalRegularModelNoMinusOneComponentStatement.{u})
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsMinimalRegularModel c x i)
    (D : RegularModelNumericalData x) : D.type.IsMinimal := by
  intro j hj
  let s := D.components j
  let f := modelComponentι x s
  let p := modelComponentHom x s
  let : IsClosedImmersion (modelClosedFibreι x) := isClosedImmersion_modelClosedFibreι x
  let : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion
    ((modelComponentIdeal x s).subschemeι ≫ modelClosedFibreι x))
  have hzero : modelComponentH1Dimension x s = 0 := by
    simpa only [hj, zero_mul] using (D.componentGenus_eq j).symm
  rw [D.intersection_eq, D.constantDegree_eq]
  exact hEx R K c x i hc hmodel f p (isIntegral_modelComponent x s) inferInstance
    (D.ideal_invertible j) (modelComponentHom_comp_residue x s)
    (topologicalKrullDim_modelComponent c x i hc hmodel.1 s) hzero

end Langlands.AbelianScheme
