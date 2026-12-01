import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilRealizationEulerCharacteristic
import Langlands.Correspondence.Laumon.LisseTorsionModelInputs
import WeilConjectures.WeilSheaf.CohomologyShift

/-!
# The finite coefficient model from lattice reductions

The theorem `lisseTorsionModelReduction` proves `LisseTorsionModelReductionStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`): the existence of lattice reductions
and the comparisons of rank, Swan conductors and compact-support Euler characteristics imply
`LisseTorsionModelStatement`. The auxiliary results are:

* `natCast_functionField_ne_zero`: a prime `ℓ ≠ char k` is nonzero in the function field of an
  integral `k`-scheme;
* `compactEulerCharacteristic_congr`: isomorphic complexes have the same compact-support
  Euler characteristic;
* `compactEulerCharacteristic_lisseComplex_unit`: the constant lisse sheaf `ℚ̄_ℓ` placed in
  degree `0` has the compact-support Euler characteristic of the monoidal unit.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- A prime `ℓ` different from the characteristic of a field `k` is nonzero in the function
field of an integral scheme over `Spec k`: it is nonzero in `k`, since otherwise `ringChar k`
would divide `ℓ`, and it is the image of `ℓ ∈ k` under the ring homomorphism
`k ≅ Γ(Spec k) → Γ(X) → K(X)`. -/
theorem natCast_functionField_ne_zero {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k))) [IsIntegral X.left] :
    ((ℓ : ℕ) : X.left.functionField) ≠ 0 := by
  let f : k →+* X.left.functionField :=
    (X.left.presheaf.germ ⊤ (genericPoint X.left) trivial).hom.comp
      (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have hk : ((ℓ : ℕ) : k) ≠ 0 := by
    intro h0
    rw [ringChar.spec] at h0
    rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).1 h0 with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · exact (Fact.out : ringChar k ≠ ℓ) h1
  rw [← map_natCast f]
  exact (map_ne_zero _).2 hk

section Euler

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

set_option synthInstance.maxHeartbeats 400000 in
/-- **The constant lisse sheaf in degree `0` and the unit.** For a nonempty open `U` of a smooth
integral curve `X` over `k`, the complex `lisseComplex ℓ U (LisseSheaf.unit ℓ)` and the monoidal
unit of `Dᵇc(U)⟦ℚ̄_ℓ⟧` have the same compact-support Euler characteristic. They are isomorphic:
weil-conjectures's `adicSheafEquivCondensedModTensorUnitIso` identifies the module object
corresponding to the unit adic sheaf with the unit module object over the condensed coefficient
ring, `DerivedCategory.singleFunctorObjUnitIso` identifies the unit placed in degree `0` with the
unit of the derived category, and the composite isomorphism lifts to the full subcategory `Dᵇc`
(`ObjectProperty.fullyFaithfulι`). -/
theorem compactEulerCharacteristic_lisseComplex_unit
    [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U] :
    compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U (LisseSheaf.unit ℓ)) =
      compactEulerCharacteristic k ℓ (openOver X U)
          (𝟙_ (Dᵇc((openOver X U).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) := by
  refine compactEulerCharacteristic_congr k ℓ (openOver X U)
    ((ObjectProperty.fullyFaithfulι _).preimageIso ?_)
  exact (DerivedCategory.singleFunctor _ 0).mapIso
      (adicSheafEquivCondensedModTensorUnitIso ℓ _) ≪≫
    DerivedCategory.singleFunctorObjUnitIso _

end Euler

/-- **The finite coefficient model from lattice reductions.** `LisseLatticeReductionStatement`,
`LatticeReductionRankStatement`, `LatticeReductionSwanStatement` and
`LatticeReductionEulerCharacteristicStatement` imply `LisseTorsionModelStatement`.

For a lisse sheaf `F`, the finite locally constant lattice reduction `F₀` of the existence input
is the model; the Swan input applies to the open, ideal and completion datum of every
`PointCompletionChoice`, since `ℓ` is nonzero in the function field
(`natCast_functionField_ne_zero`). For a finite field `Λ` of characteristic `ℓ`, the Euler
characteristic input for the lattice reduction `Λ_U` of `ℚ̄_ℓ` and
`compactEulerCharacteristic_lisseComplex_unit` give the second clause. -/
theorem lisseTorsionModelReduction : LisseTorsionModelReductionStatement.{u} := by
  intro hEx hRank hSwan hEC k _ _ ℓ _ _ X _ _ _ _ _ U _
  refine ⟨fun F ↦ ?_, fun Λ _ _ hΛ ↦ ?_⟩
  · obtain ⟨Λ, _, _, hΛ, F₀, hF₀, hred⟩ := (hEx k ℓ X U).1 F
    refine ⟨Λ, inferInstance, inferInstance, hΛ, F₀, hF₀, hRank X.left U ℓ Λ F F₀ hred,
      hEC k ℓ X U Λ F F₀ hF₀ hred, fun z c ↦ ?_⟩
    exact hSwan X.left U c.W c.Q c.datum ℓ (natCast_functionField_ne_zero ℓ X) Λ F F₀ hred
  · obtain ⟨hflc, hred⟩ := (hEx k ℓ X U).2 Λ hΛ
    rw [hEC k ℓ X U Λ _ _ hflc hred]
    exact compactEulerCharacteristic_lisseComplex_unit k ℓ X U

end Langlands.Henniart.Laumon
