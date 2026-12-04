import Langlands.AbelianScheme.RegularModel.NumericalType
import Langlands.AbelianScheme.RegularModel.PicardTorsionSpecializationStatement
import Mathlib.RingTheory.Length
import WeilConjectures.AlgebraicGeometry.Curve
import WeilConjectures.AlgebraicGeometry.Modules.Invertible
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module

/-! # The numerical type of the closed fibre of a regular model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

section Components

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (x : X ⟶ Spec (.of R))

local notation "Y" => modelClosedFibre x
local notation "k" => IsLocalRing.ResidueField R

/-- Indices for the irreducible components of the closed fibre. -/
abbrev ModelComponentIndex := ↥(irreducibleComponents Y)

/-- The ideal cutting out an irreducible component with its reduced induced structure. -/
def modelComponentIdeal (s : ModelComponentIndex x) : (modelClosedFibre x).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨s.1, isClosed_of_mem_irreducibleComponents s.1 s.2⟩

/-- The reduced irreducible component of the closed fibre as a scheme. -/
abbrev modelComponent (s : ModelComponentIndex x) : Scheme.{u} :=
  (modelComponentIdeal x s).subscheme

/-- The inclusion of the reduced component into the total model. -/
abbrev modelComponentι (s : ModelComponentIndex x) : modelComponent x s ⟶ X :=
  (modelComponentIdeal x s).subschemeι ≫ modelClosedFibreι x

/-- The morphism from the reduced component to the residue field spectrum. -/
abbrev modelComponentHom (s : ModelComponentIndex x) : modelComponent x s ⟶ Spec (.of k) :=
  (modelComponentIdeal x s).subschemeι ≫ modelClosedFibreHom x

/-- The multiplicity of a component is the length of the local ring of the fibre at
its generic point. -/
def modelComponentMultiplicity (s : ModelComponentIndex x) : ℕ∞ :=
  let η := s.2.1.genericPoint
  let A := (modelClosedFibre x).presheaf.stalk η
  Module.length A A

/-- The dimension of a component's global functions over the residue field. -/
def modelComponentConstantDegree (s : ModelComponentIndex x) : ℕ :=
  letI := (modelComponentHom x s).ΓAlgebra
  Module.finrank k Γ(modelComponent x s, ⊤)

/-- The first structure-sheaf cohomology dimension of a component over the residue field. -/
def modelComponentH1Dimension (s : ModelComponentIndex x) : ℕ :=
  letI : (modelComponent x s).Over (Spec (.of k)) := ⟨modelComponentHom x s⟩
  Scheme.arithmeticGenus k (modelComponent x s)

/-- The intersection number is the degree of the dual of the ideal of the second
component restricted to the first component. On a regular model the component
ideals are invertible. -/
def modelComponentIntersection (s t : ModelComponentIndex x) : ℤ :=
  letI : (modelComponent x s).Over (Spec (.of k)) := ⟨modelComponentHom x s⟩
  ((Scheme.Modules.pullback (modelComponentι x s)).obj
    (modelComponentι x t).ker.toModulesᵛ).degree k

/-- A numerical type computed from the actual closed fibre, with its enumeration of
components. Each component's cohomology dimension over the residue field is the
product of its constant-field degree and the genus over its constant field. -/
structure RegularModelNumericalData where
  type : NumericalType
  components : Fin type.n ≃ ModelComponentIndex x
  ideal_invertible : ∀ j, (modelComponentι x (components j)).ker.IsInvertible
  multiplicity_eq : ∀ j, modelComponentMultiplicity x (components j) =
    ((type.multiplicity j).toNat : ℕ∞)
  constantDegree_eq : ∀ j, type.constantDegree j =
    (modelComponentConstantDegree x (components j) : ℤ)
  componentGenus_eq : ∀ j, type.componentGenus j * (type.constantDegree j).toNat =
    modelComponentH1Dimension x (components j)
  intersection_eq : ∀ i j, type.intersection i j =
    modelComponentIntersection x (components i) (components j)

end Components

/-- A regular proper model has the numerical type of its special fibre. Its genus
is the genus of the generic curve. Relative minimality excludes a `(-1)`-index,
and a rational point of the generic curve gives a component of multiplicity
and constant-field degree one (Stacks Project, Semistable Reduction,
Lemmas 11.3, 11.5 and 11.7). -/
def RegularModelNumericalDataStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X),
    IsSmoothProperCurve c → IsRegularProperModel c x i →
      ∃ D : RegularModelNumericalData x, D.type.HasGenus (c.genus : ℤ) ∧
        (IsMinimalRegularModel c x i → D.type.IsMinimal) ∧
        ((∃ s : Spec (.of K) ⟶ C, s ≫ c = 𝟙 _) →
          ∃ j, D.type.multiplicity j = 1 ∧ D.type.constantDegree j = 1)

end Langlands.AbelianScheme
