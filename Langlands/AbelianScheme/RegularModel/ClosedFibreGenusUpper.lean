import Langlands.AbelianScheme.RegularModel.ModelComponentEuler
import Langlands.AbelianScheme.RegularModel.NumericalTypeEntryBoundProof
import Langlands.AlgebraicGeometry.SchemeLocalFiberDimension
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! # The reduced closed-fibre genus is at most the generic genus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped BigOperators AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

/-- The reduction of a scheme has the same underlying topological space. -/
def nilradicalSubschemeHomeomorph (W : Scheme.{u}) : W.nilradical.subscheme ≃ₜ W :=
  let j := W.nilradical.subschemeι
  have h : Set.range j = Set.univ := by
    rw [W.nilradical.range_subschemeι, Scheme.support_nilradical]; rfl
  j.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ W))

@[simp]
theorem nilradicalSubschemeHomeomorph_apply (W : Scheme.{u}) (z : W.nilradical.subscheme) :
    nilradicalSubschemeHomeomorph W z = W.nilradical.subschemeι z := rfl

section RegularModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)

local notation "k" => ResidueField R
local notation "Y" => modelClosedFibre x
local notation "p" => modelClosedFibreHom x
set_option quotPrecheck false in
local notation "Z" => (modelClosedFibre x).nilradical.subscheme
set_option quotPrecheck false in
local notation "r" => (modelClosedFibre x).nilradical.subschemeι ≫ modelClosedFibreHom x

/-- The reduction has the same underlying topological space as the closed fibre. -/
def modelClosedFibreReductionHomeomorph : Z ≃ₜ Y :=
  let j := (Y).nilradical.subschemeι
  have h : Set.range j = Set.univ := by rw [(Y).nilradical.range_subschemeι, Scheme.support_nilradical]; rfl
  j.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ Y))

@[simp]
theorem modelClosedFibreReductionHomeomorph_apply (z : Z) :
    modelClosedFibreReductionHomeomorph x z = (Y).nilradical.subschemeι z := rfl

include hc hmodel in
/-- The closed fibre is geometrically connected and both it and its reduction
have dimension one. -/
theorem regularProperModel_closedFibre_dim_and_connected :
    topologicalKrullDim Y = 1 ∧ topologicalKrullDim Z = 1 ∧ GeometricallyConnected p := by
  let : GeometricallyConnected x := regularProperModel_geometricallyConnected c x i hc hmodel
  have hp : GeometricallyConnected p := inferInstanceAs (GeometricallyConnected
    (pullback.snd x (Spec.algebraMap R k)))
  let F := x.fiber (closedPoint R)
  let e : Y ≃ₜ F := Scheme.homeoOfIso (modelClosedFibreIsoFibre x)
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton p
  have : Nonempty F := ⟨e (Classical.arbitrary Y)⟩
  have hF : topologicalKrullDim F = 1 := by
    change topologicalKrullDim (x.fiber (closedPoint R)) = 1
    rw [Langlands.AlgebraicGeometry.SchemeFiberGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents]
    have hd (s : irreducibleComponents F) : topologicalKrullDim s.1 = 1 :=
      regularProperModel_fibre_component_dim c x i hc hmodel (closedPoint R) s.1 s.2
    rw [show (⨆ s : irreducibleComponents F, topologicalKrullDim s.1) =
        ⨆ _ : irreducibleComponents F, (1 : WithBot ℕ∞) from iSup_congr hd]
    obtain ⟨S, hS, _⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      ({Classical.arbitrary F} : Set F) isIrreducible_singleton
    let : Nonempty (irreducibleComponents F) := ⟨⟨S, hS⟩⟩
    exact iSup_const
  have hY := (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans hF
  have hZ := (IsHomeomorph.topologicalKrullDim_eq _ (modelClosedFibreReductionHomeomorph x).isHomeomorph).trans hY
  exact ⟨hY, hZ, hp⟩

include hc hmodel in
private theorem finrankΓ_reducedClosedFibre_eq_one
    (hpoint : ∃ t : Spec (.of K) ⟶ C, t ≫ c = 𝟙 _) : (r).finrankΓ = 1 := by
  let : IsProper x := hmodel.2.1
  let : IsProper r := inferInstanceAs (IsProper ((Y).nilradical.subschemeι ≫ p))
  let : GeometricallyConnected p := (regularProperModel_closedFibre_dim_and_connected c x i hc hmodel).2.2
  let : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton p
  let : ConnectedSpace Z := (modelClosedFibreReductionHomeomorph x).connectedSpace_iff.mpr inferInstance
  obtain ⟨s, hs, _⟩ := exists_regular_rationalPoint_modelClosedFibre c x i hmodel hpoint
  exact finrankΓ_eq_one_of_reduced_connected_of_point r s.liftNilradical
    (by rw [← Category.assoc, Scheme.Hom.liftNilradical_subschemeι, hs])

include hc hmodel in
/-- For a pointed model the genus of the reduction is given by the component
Euler formula and is at most the numerical genus. Equality forces all
multiplicities to be one. -/
theorem numericalData_reducedClosedFibre_genus
    (D : RegularModelNumericalData x) (hgen : D.type.HasGenus (c.genus : ℤ))
    (hmin : D.type.IsMinimal) (j : Fin D.type.n) (hj : D.type.multiplicity j = 1)
    (hpoint : ∃ t : Spec (.of K) ⟶ C, t ≫ c = 𝟙 _) :
    let : (Z).Over (Spec (.of k)) := ⟨r⟩
    let h := Scheme.arithmeticGenus k Z
    (2 * ((h : ℤ) - 1) =
      (∑ t, (2 * D.type.constantDegree t * ((D.type.componentGenus t : ℤ) - 1) -
        D.type.intersection t t)) + ∑ t, ∑ u, D.type.intersection t u) ∧
      h ≤ c.genus ∧ (h = c.genus → ∀ t, D.type.multiplicity t = 1) := by
  let : IsProper x := hmodel.2.1
  let : IsProper r := inferInstanceAs (IsProper ((Y).nilradical.subschemeι ≫ p))
  let : (Z).Over (Spec (.of k)) := ⟨r⟩
  let h := Scheme.arithmeticGenus k Z
  have hdim := (regularProperModel_closedFibre_dim_and_connected c x i hc hmodel).2.1
  have hχ := numericalData_reducedClosedFibreEuler c x i hc hmodel D
  have hstruct : (𝟙_ (Z).Modules).eulerChar k = 1 - (h : ℤ) := by
    have he := eulerChar_unit_eq_finrankΓ_sub_arithmeticGenus_of_dim_le_one r hdim.le
    change (𝟙_ (Z).Modules).eulerChar k = ((r).finrankΓ : ℤ) - (h : ℤ) at he
    rw [finrankΓ_reducedClosedFibre_eq_one c x i hc hmodel hpoint, Nat.cast_one] at he
    exact he
  let a (j : Fin D.type.n) :=
    2 * D.type.constantDegree j * ((D.type.componentGenus j : ℤ) - 1) - D.type.intersection j j
  have hsum : (∑ j, (2 * D.type.constantDegree j * (1 - (D.type.componentGenus j : ℤ)) +
      D.type.intersection j j)) = -(∑ j, a j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by unfold a; ring
  change 2 * (𝟙_ (Z).Modules).eulerChar k = _ at hχ
  rw [hstruct, hsum] at hχ
  have heq : 2 * ((h : ℤ) - 1) = (∑ j, a j) + ∑ j, ∑ t, D.type.intersection j t := by
    linarith only [hχ]
  obtain ⟨hle, hsharp⟩ := D.type.reducedGenus_le_of_hasGenus (c.genus : ℤ) (h : ℤ) hmin hgen j hj heq
  exact ⟨heq, by exact_mod_cast hle, fun he ↦ hsharp (by exact_mod_cast he)⟩

end RegularModel

end Langlands.AbelianScheme
