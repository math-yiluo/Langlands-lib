import Langlands.Automorphic.DivisionMemberLocalComponentStatement
import Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients
import Langlands.TraceFormula.L2Factorization.FiniteClauses
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # The local component at a finite place of an irreducible summand of `L²([G'])`: proof

The module proves `DivisionMemberLocalComponentStatement` as the theorem
`divisionMemberLocalComponent`. Let `E` be a number field, `A` a finite-dimensional `E`-algebra
whose unit group scheme `G'` is connected reductive, `T` an irreducible closed invariant subspace
of `L²([G'])` and `w` a finite place of `E`.

* `Langlands.TraceFormula.L2Factorization.exists_finite_factor`, with
  `Langlands.finitePlaceFactorOccurrence`, gives an irreducible admissible representation `ρ` of
  `G'(E_w)` and a nonzero equivariant linear map from `ρ` to `T`.
* `Langlands.TraceFormula.IsotypicTrace.inner_mem_biSmoothMatrixCoefficients` puts every
  coefficient `g ↦ ⟪y, R'(g) z⟫` of `T` at `w`, for `y`, `z ∈ T` fixed by open subgroups of
  `G'(E_w)`, in the span of the coefficients of `ρ` with smooth functionals and smooth vectors
  (`summand_inner_mem`).
* The representation `π = ρ ∘ e` of `(E_w ⊗[E] A)ˣ`, for the isomorphism of topological groups
  `e : (E_w ⊗[E] A)ˣ ≃ₜ* G'(E_w)` inverse to `FiniteAlgebraUnits.PlaceChart.placeChart`, is
  irreducible and admissible, and `e` agrees with the inverse of `placeUnitChart w`
  (`placeChart_refl_symm_apply`). Hence the coefficients of `T` at `w`, restricted to the units,
  are in the span of the coefficients of `π` (`localComponent_of_factor`).

The proof does not use that `A` is central, its dimension, or that its nonzero elements are
units. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GodementJacquet Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.L2Factorization

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A]

/-- The inverse of the chart `G'(E_w) ≃ₜ* (E_w ⊗[E] A)ˣ` of
`FiniteAlgebraUnits.PlaceChart.placeChart` for the identity of `E_w ⊗[E] A` agrees with the
inverse of `placeUnitChart w`. -/
theorem placeChart_refl_symm_apply (w : Langlands.Global.FinitePlace E)
    [TopologicalSpace (FiniteCompletion E w ⊗[E] A)]
    [IsModuleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)]
    (u : (FiniteCompletion E w ⊗[E] A)ˣ) :
    (FiniteAlgebraUnits.PlaceChart.placeChart A w
        (AlgEquiv.refl : FiniteCompletion E w ⊗[E] A ≃ₐ[FiniteCompletion E w] _)).symm u =
      (placeUnitChart w).symm u := by
  apply (FiniteAlgebraUnits.PlaceChart.placeChart A w
    (AlgEquiv.refl : FiniteCompletion E w ⊗[E] A ≃ₐ[FiniteCompletion E w] _)).injective
  rw [ContinuousMulEquiv.apply_symm_apply, FiniteAlgebraUnits.PlaceChart.placeChart_apply]
  ext
  change (u : FiniteCompletion E w ⊗[E] A) =
    ((placeUnitChart w ((placeUnitChart w).symm u) : (FiniteCompletion E w ⊗[E] A)ˣ) :
      FiniteCompletion E w ⊗[E] A)
  rw [MulEquiv.apply_symm_apply]

/-- At a unit `x` of `E_w ⊗[E] A`, the coefficient `placeCoefficient hG' w y z` is
`⟪y, R'(x) z⟫`, with `x` read in `G'(E_w)` through `placeUnitChart w`. -/
theorem placeCoefficient_of_isUnit
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (w : Langlands.Global.FinitePlace E)
    (y z : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))
    {x : FiniteCompletion E w ⊗[E] A} (h : IsUnit x) :
    placeCoefficient hG' w y z x = inner ℂ y (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
      (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        (.inr w) ((placeUnitChart w).symm h.unit)) z) := by
  unfold placeCoefficient
  exact dite_eq_left h

/-- On a unit `u` of `E_w ⊗[E] A`, the coefficient `placeCoefficient hG' w y z` is `⟪y, R'(e u) z⟫`
for the inverse `e` of the chart `FiniteAlgebraUnits.PlaceChart.placeChart` for the identity. -/
theorem placeCoefficient_coe_unit
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (w : Langlands.Global.FinitePlace E)
    [TopologicalSpace (FiniteCompletion E w ⊗[E] A)]
    [IsModuleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)]
    (y z : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))
    (u : (FiniteCompletion E w ⊗[E] A)ˣ) :
    placeCoefficient hG' w y z u = inner ℂ y (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
      (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        (.inr w) ((FiniteAlgebraUnits.PlaceChart.placeChart A w
          (AlgEquiv.refl : FiniteCompletion E w ⊗[E] A ≃ₐ[FiniteCompletion E w] _)).symm u)) z) := by
  have hu : (placeUnitChart w).symm u.isUnit.unit = (placeUnitChart w).symm u :=
    congrArg _ (Units.ext rfl)
  refine (placeCoefficient_of_isUnit hG' w y z u.isUnit).trans ?_
  rw [placeChart_refl_symm_apply]
  exact congrArg (fun v => inner ℂ y (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
      (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        (.inr w) v) z)) hu

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance localComponentUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance localComponentUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

section Factor

/-- The local points of `G'` at a finite place are totally disconnected. -/
local instance placeGroupPoints_totallyDisconnectedSpace (w : Langlands.Global.FinitePlace E) :
    TotallyDisconnectedSpace
      (PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A w

variable (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
  (w : Langlands.Global.FinitePlace E)
  (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
  (hT : Langlands.Analysis.IsIrreducibleSubrepresentation
    (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG') T)

section Occurrence

variable [CompleteSpace T] {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ
    (PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w)) V)
  (hρ : IsAdmissible ρ) (hρirr : ρ.IsIrreducible) (j : V →ₗ[ℂ] T) (hj0 : j ≠ 0)
  (hj : ∀ y x, j (ρ y x) = restrictAction (Rb E _ hG') T (summand_invariant E _ hG' T hT)
    (ofPlace E _ (.inr w) y) (j x))

include hρ hρirr hj0 hj in
/-- Let `ρ` be an irreducible admissible representation of `G'(E_w)` with a nonzero equivariant
linear map `j` to the irreducible summand `T`. For `y`, `z ∈ T` fixed by open subgroups of
`G'(E_w)`, the coefficient `g ↦ ⟪y, R'(g) z⟫` on `G'(E_w)` is in the span of the coefficients of
`ρ` with smooth functionals and smooth vectors. -/
theorem summand_inner_mem
    {y z : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))}
    (hy : y ∈ T) (hz : z ∈ T) (hys : IsPlaceSmooth hG' w y) (hzs : IsPlaceSmooth hG' w z) :
    (fun g => inner ℂ y (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
      (ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w) g) z)) ∈
      biSmoothMatrixCoefficients ρ := by
  obtain ⟨Ky, hKyo, hKy⟩ := hys
  obtain ⟨Kz, hKzo, hKz⟩ := hzs
  exact inner_mem_biSmoothMatrixCoefficients
    (restrictAction (Rb E _ hG') T (summand_invariant E _ hG' T hT)) (ofPlace E _ (.inr w)) ρ
    (summand_restrict_inner E _ hG' T hT) (summand_restrict_continuous_place E _ hG' T hT w)
    (exists_split E _ w) (summand_restrict_irreducible E _ hG' T hT) hρ hρirr j hj hj0
    ⟨Ky, hKyo⟩ ⟨Kz, hKzo⟩ ⟨y, hy⟩ ⟨z, hz⟩ (fun k hk => Subtype.ext (hKy k hk))
    (fun k hk => Subtype.ext (hKz k hk))

include hρ hρirr hj0 hj in
/-- An irreducible admissible representation `ρ` of `G'(E_w)` with a nonzero equivariant linear
map to the irreducible summand `T` gives, through the chart `(E_w ⊗[E] A)ˣ ≃ₜ* G'(E_w)`, the
representation `π` of `DivisionMemberLocalComponentStatement`. -/
theorem localComponent_of_factor :
    letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
      moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ (FiniteCompletion E w ⊗[E] A)ˣ V),
      Langlands.IsAdmissible π ∧ π.IsIrreducible ∧
      ∀ f ∈ memberCoefficients hG' w T,
        (fun u : (FiniteCompletion E w ⊗[E] A)ˣ => f u) ∈ biSmoothMatrixCoefficients π := by
  let : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
    moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
  have : IsModuleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) := ⟨rfl⟩
  let e := (FiniteAlgebraUnits.PlaceChart.placeChart A w
    (AlgEquiv.refl : FiniteCompletion E w ⊗[E] A ≃ₐ[FiniteCompletion E w] _)).symm
  refine ⟨V, inferInstance, inferInstance, ρ.comp e.toMonoidHom,
    isAdmissible_comp_continuousMulEquiv ρ e hρ,
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff ρ e.toMulEquiv).mpr hρirr, ?_⟩
  rintro f ⟨y, hy, z, hz, hys, hzs, rfl⟩
  have key := biSmoothMatrixCoefficients_comp ρ e
    (summand_inner_mem hG' w T hT ρ hρ hρirr j hj0 hj hy hz hys hzs)
  have hfun : (fun u : (FiniteCompletion E w ⊗[E] A)ˣ => placeCoefficient hG' w y z u) =
      fun u => inner ℂ y (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
        (ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w) (e u)) z) :=
    funext fun u => placeCoefficient_coe_unit hG' w y z u
  rw [hfun]
  exact key

end Occurrence

include hT in
/-- **The local component at `w`.** For an irreducible closed invariant subspace `T` of
`L²([G'])` and a finite place `w`, there is an irreducible admissible representation `π` of
`(E_w ⊗[E] A)ˣ` whose coefficients span a space containing the restrictions to the units of all
coefficients of `T` at `w`. -/
theorem exists_localComponent :
    letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
      moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ (FiniteCompletion E w ⊗[E] A)ˣ V),
      Langlands.IsAdmissible π ∧ π.IsIrreducible ∧
      ∀ f ∈ memberCoefficients hG' w T,
        (fun u : (FiniteCompletion E w ⊗[E] A)ˣ => f u) ∈ biSmoothMatrixCoefficients π := by
  have : CompleteSpace T := hT.1.completeSpace_coe
  exact (exists_finite_factor E _ hG' T hT finitePlaceFactorOccurrence w).elim fun _ h =>
    h.elim fun _ h => h.elim fun _ h => h.elim fun ρ h =>
      h.2.2.elim fun j hj => localComponent_of_factor hG' w T hT ρ h.1 h.2.1 j hj.1 hj.2

end Factor

/-- `DivisionMemberLocalComponentStatement` holds, by `exists_localComponent`. -/
theorem divisionMemberLocalComponent : DivisionMemberLocalComponentStatement :=
  fun _E _ _ _r _A _ _ _ _ _ _ hG' w T hT => exists_localComponent hG' w T hT

end Langlands.Automorphic.DivisionHeckeClass
