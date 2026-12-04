import Langlands.Geometry.Building.Admissible.DescentGaloisTransport
import Langlands.Geometry.Building.Admissible.IntegerMaps
import Langlands.Geometry.Building.UnramifiedBuildingDescentReduction
import Langlands.GroupScheme.Rational.CharacterGaloisAction
import Langlands.Geometry.Building.KPApartmentGaloisTransport

/-!
# Coefficient conjugation of admissible maps over the maximal unramified extension

For a field extension `K/k` and a group `G` over `k`, `Aut(K/k)` acts on the central factor
`V(A_{G_K}) = Hom(X^*_K(G_K), ℝ)` of the enlarged building of `G_K`, dually to its action on
rational characters (`centralGaloisAction`). Through coefficient conjugation of points this action
intertwines the action of `G(K)` (`centralGaloisMap_smul`).

The structure `CoefficientConjugation` collects an action of `Aut(K/k)` on the reduced building
of a building datum over `K`, compatible with coefficient conjugation of points and induced on the
base apartment by affine automorphisms. The resulting action on enlarged buildings defines the
conjugate `σ ⋆ θ = σ ∘ θ ∘ σ⁻¹` of a map of enlarged buildings (`CoefficientConjugation.conj`).
The conjugate of an admissible map in the sense of KP Definition 14.0.1 is again admissible
(`CoefficientConjugation.isAdmissibleEnlargedMap_conj`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-! ### The dual action on the central factor -/

section Central

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (G : GroupScheme (Spec (CommRingCat.of k))) (v : Valuation K (WithZero (Multiplicative ℤ)))

/-- The coefficient conjugation of `V(A_{G_K}) = Hom(X^*_K(G_K), ℝ)` by `σ`, dual to the action
on rational characters: `(σ c)(χ) = c(σ⁻¹ χ)`. -/
def centralGaloisMap (σ : K ≃ₐ[k] K)
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) :
    IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G) :=
  (IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G)).symm
    ((IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) c).comp
      (rationalCharacters.galoisRepresentation k K G σ⁻¹).toAddMonoidHom)

theorem centralGaloisMap_apply (σ : K ≃ₐ[k] K)
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G))
    (χ : rationalCharacters (baseChanged k K G)) :
    IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G)
        (centralGaloisMap k K G v σ c) χ =
      IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) c
        (rationalCharacters.galoisRepresentation k K G σ⁻¹ χ) := by
  simp only [centralGaloisMap, LinearEquiv.apply_symm_apply]
  rfl

theorem centralGaloisMap_ext {c c' : IntegerValuationBuildingData.EnlargedCentral v
      (baseChanged k K G)}
    (h : ∀ χ, IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) c χ =
      IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) c' χ) :
    c = c' :=
  (IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G)).injective
    (AddMonoidHom.ext h)

theorem centralGaloisMap_mul (σ τ : K ≃ₐ[k] K)
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) :
    centralGaloisMap k K G v (σ * τ) c = centralGaloisMap k K G v σ (centralGaloisMap k K G v τ c) := by
  apply centralGaloisMap_ext k K G v
  intro χ
  rw [centralGaloisMap_apply, centralGaloisMap_apply, centralGaloisMap_apply, mul_inv_rev,
    map_mul, Module.End.mul_apply]

theorem centralGaloisMap_one
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) :
    centralGaloisMap k K G v 1 c = c := by
  apply centralGaloisMap_ext k K G v
  intro χ
  rw [centralGaloisMap_apply, inv_one, map_one, Module.End.one_apply]

theorem centralGaloisMap_add (σ : K ≃ₐ[k] K)
    (c c' : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) :
    centralGaloisMap k K G v σ (c + c') = centralGaloisMap k K G v σ c + centralGaloisMap k K G v σ c' := by
  apply centralGaloisMap_ext k K G v
  intro χ
  simp only [centralGaloisMap_apply, map_add, AddMonoidHom.add_apply]

theorem centralGaloisMap_zero (σ : K ≃ₐ[k] K) :
    centralGaloisMap k K G v σ 0 = 0 := by
  apply centralGaloisMap_ext k K G v
  intro χ
  rw [centralGaloisMap_apply, map_zero]
  rfl

theorem centralGaloisMap_smul_real (σ : K ≃ₐ[k] K) (r : ℝ)
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) :
    centralGaloisMap k K G v σ (r • c) = r • centralGaloisMap k K G v σ c := by
  apply centralGaloisMap_ext k K G v
  intro χ
  simp only [centralGaloisMap_apply, map_smul, AddMonoidHom.smul_apply]

/-- The coefficient action of `Aut(K/k)` on `V(A_{G_K})` by real linear automorphisms. -/
def centralGaloisAction :
    (K ≃ₐ[k] K) →* (IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G) ≃ₗ[ℝ]
      IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) where
  toFun σ :=
    { toFun := centralGaloisMap k K G v σ
      invFun := centralGaloisMap k K G v σ⁻¹
      map_add' := centralGaloisMap_add k K G v σ
      map_smul' := centralGaloisMap_smul_real k K G v σ
      left_inv := fun c => by
        rw [← centralGaloisMap_mul, inv_mul_cancel, centralGaloisMap_one]
      right_inv := fun c => by
        rw [← centralGaloisMap_mul, mul_inv_cancel, centralGaloisMap_one] }
  map_one' := LinearEquiv.ext (centralGaloisMap_one k K G v)
  map_mul' σ τ := LinearEquiv.ext (centralGaloisMap_mul k K G v σ τ)

theorem centralGaloisAction_apply (σ : K ≃ₐ[k] K)
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) :
    centralGaloisAction k K G v σ c = centralGaloisMap k K G v σ c :=
  rfl

/-- The real order of a character value at a conjugated point, for a character `χ = σ ψ`. -/
theorem order_rationalCharacterEval_rationalConjugate_of_eq (σ : K ≃ₐ[k] K)
    (hv : ∀ t : Kˣ, IntegerValuation.order v (Units.map σ.toMonoidHom t) =
      IntegerValuation.order v t)
    (g : rationalPoints (baseChanged k K G)) (χ ψ : rationalCharacters (baseChanged k K G))
    (h : rationalCharacters.galoisRepresentation k K G σ ψ = χ) :
    IntegerValuation.order v
        (rationalCharacterEval (G := baseChanged k K G) χ (rationalConjugate k K G σ g)) =
      IntegerValuation.order v (rationalCharacterEval (G := baseChanged k K G) ψ g) := by
  rw [rationalCharacterEval_rationalConjugate_of_eq k K G σ χ ψ h g, hv]

private theorem smul_apply_baseChanged (g : rationalPoints (baseChanged k K G))
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G))
    (ψ : rationalCharacters (baseChanged k K G)) :
    IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) (g • c) ψ =
      IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) c ψ -
        IntegerValuation.order v (rationalCharacterEval (G := baseChanged k K G) ψ g) :=
  IntegerValuationBuildingData.EnlargedCentral.smul_apply v (baseChanged k K G) g c ψ

private theorem centralGaloisMap_smul_left (σ : K ≃ₐ[k] K)
    (g : rationalPoints (baseChanged k K G))
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G))
    (χ : rationalCharacters (baseChanged k K G)) :
    IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G)
        (centralGaloisMap k K G v σ (g • c)) χ =
      IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) c
          (rationalCharacters.galoisRepresentation k K G σ⁻¹ χ) -
        IntegerValuation.order v
          (rationalCharacterEval (G := baseChanged k K G)
          (rationalCharacters.galoisRepresentation k K G σ⁻¹ χ) g) := by
  rw [centralGaloisMap_apply]
  exact smul_apply_baseChanged k K G v g c (rationalCharacters.galoisRepresentation k K G σ⁻¹ χ)

private theorem centralGaloisMap_smul_right (σ : K ≃ₐ[k] K)
    (g : rationalPoints (baseChanged k K G))
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G))
    (χ : rationalCharacters (baseChanged k K G)) :
    IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G)
        (rationalConjugate k K G σ g • centralGaloisMap k K G v σ c) χ =
      IntegerValuationBuildingData.EnlargedCentral.equiv v (baseChanged k K G) c
          (rationalCharacters.galoisRepresentation k K G σ⁻¹ χ) -
        IntegerValuation.order v (rationalCharacterEval χ (rationalConjugate k K G σ g)) := by
  rw [IntegerValuationBuildingData.EnlargedCentral.smul_apply, centralGaloisMap_apply]

/-- The dual coefficient action intertwines the action of `G(K)` on the central factor
through coefficient conjugation of points. -/
theorem centralGaloisMap_smul (σ : K ≃ₐ[k] K)
    (hv : ∀ t : Kˣ, IntegerValuation.order v (Units.map σ.toMonoidHom t) =
      IntegerValuation.order v t) (g : rationalPoints (baseChanged k K G))
    (c : IntegerValuationBuildingData.EnlargedCentral v (baseChanged k K G)) :
    centralGaloisMap k K G v σ (g • c) =
      rationalConjugate k K G σ g • centralGaloisMap k K G v σ c := by
  apply centralGaloisMap_ext k K G v
  intro χ
  rw [centralGaloisMap_smul_left, centralGaloisMap_smul_right]
  generalize hψ : rationalCharacters.galoisRepresentation k K G σ⁻¹ χ = ψ
  have h : rationalCharacters.galoisRepresentation k K G σ ψ = χ := by
    rw [← hψ]
    exact rationalCharacters.galoisRepresentation_self_inv k K G σ χ
  rw [order_rationalCharacterEval_rationalConjugate_of_eq k K G v σ hv g χ ψ h]

end Central

/-! ### Coefficient conjugation of admissible maps -/

section Conjugation

open IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {v : Valuation K (WithZero (Multiplicative ℤ))}

/-- Coefficient conjugation data on a building datum `B` over `K` of a group `G` defined over
`k`: an action of `Aut(K/k)` on the reduced building intertwining coefficient conjugation of
points, induced on the base apartment by affine automorphisms whose linear parts come from a
linear action on `V(S)`; on the central factor this action is compatible with the dual action
`centralGaloisMap`. -/
structure CoefficientConjugation {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom (baseChanged k K G).X.hom]
    (B : IntegerValuationBuildingData v (baseChanged k K G)) where
  /-- The action on the reduced building. -/
  reduced : (K ≃ₐ[k] K) →* Equiv.Perm B.ReducedBuilding
  reduced_smul : ∀ (σ : K ≃ₐ[k] K) (g : rationalPoints (baseChanged k K G))
    (x : B.ReducedBuilding), reduced σ (g • x) = rationalConjugate k K G σ g • reduced σ x
  /-- The action on the base apartment by affine automorphisms. -/
  apartment : (K ≃ₐ[k] K) →* (B.Apartment ≃ᵃ[ℝ] B.Apartment)
  reduced_apartmentMap : ∀ (σ : K ≃ₐ[k] K) (x : B.Apartment),
    reduced σ (B.apartmentMap x) = B.apartmentMap (apartment σ x)
  /-- The linear action on `V(S)`. -/
  cocharacter : (K ≃ₐ[k] K) →* (V B.S ≃ₗ[ℝ] V B.S)
  apartment_linear : ∀ (σ : K ≃ₐ[k] K) (w : V B.S),
    (apartment σ).linear (Submodule.Quotient.mk w : TranslationSpace B.i) =
      (Submodule.Quotient.mk (cocharacter σ w) : TranslationSpace B.i)
  central_cocharacter : ∀ (σ : K ≃ₐ[k] K) (w : V B.S),
    (B.enlargedTranslation (cocharacter σ w)).2 =
      centralGaloisMap k K G v σ (B.enlargedTranslation w).2

namespace CoefficientConjugation

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom (baseChanged k K G).X.hom]
  {B : IntegerValuationBuildingData v (baseChanged k K G)} (Γ : CoefficientConjugation B)

/-- The action on the enlarged building `B̃ = B × V(A_{G_K})`. -/
def enlarged (σ : K ≃ₐ[k] K) (x : B.EnlargedBuilding) : B.EnlargedBuilding :=
  (Γ.reduced σ x.1, centralGaloisMap k K G v σ x.2)

@[simp] theorem enlarged_fst (σ : K ≃ₐ[k] K) (x : B.EnlargedBuilding) :
    (Γ.enlarged σ x).1 = Γ.reduced σ x.1 :=
  rfl

@[simp] theorem enlarged_snd (σ : K ≃ₐ[k] K) (x : B.EnlargedBuilding) :
    (Γ.enlarged σ x).2 = centralGaloisMap k K G v σ x.2 :=
  rfl

theorem enlarged_mk_zero (σ : K ≃ₐ[k] K) (y : B.ReducedBuilding) :
    Γ.enlarged σ (y, 0) = (Γ.reduced σ y, 0) :=
  Prod.ext rfl (centralGaloisMap_zero k K G v σ)

theorem enlarged_mul (σ τ : K ≃ₐ[k] K) (x : B.EnlargedBuilding) :
    Γ.enlarged (σ * τ) x = Γ.enlarged σ (Γ.enlarged τ x) := by
  unfold enlarged
  rw [map_mul, Equiv.Perm.mul_apply, centralGaloisMap_mul]

theorem enlarged_one (x : B.EnlargedBuilding) : Γ.enlarged 1 x = x := by
  unfold enlarged
  rw [map_one, Equiv.Perm.one_apply, centralGaloisMap_one]

theorem enlarged_inv_enlarged (σ : K ≃ₐ[k] K) (x : B.EnlargedBuilding) :
    Γ.enlarged σ⁻¹ (Γ.enlarged σ x) = x := by
  rw [← enlarged_mul, inv_mul_cancel, enlarged_one]

theorem enlarged_enlarged_inv (σ : K ≃ₐ[k] K) (x : B.EnlargedBuilding) :
    Γ.enlarged σ (Γ.enlarged σ⁻¹ x) = x := by
  rw [← enlarged_mul, mul_inv_cancel, enlarged_one]

theorem enlarged_smul
    (hv : ∀ (σ : K ≃ₐ[k] K) (t : Kˣ), IntegerValuation.order v (Units.map σ.toMonoidHom t) =
      IntegerValuation.order v t)
    (σ : K ≃ₐ[k] K) (g : rationalPoints (baseChanged k K G)) (x : B.EnlargedBuilding) :
    Γ.enlarged σ (g • x) = rationalConjugate k K G σ g • Γ.enlarged σ x :=
  Prod.ext (Γ.reduced_smul σ g x.1) (centralGaloisMap_smul k K G v σ (hv σ) g x.2)

/-- The action on the enlarged base apartment `Ã = A × V(A_{G_K})`. -/
def enlargedApartment (σ : K ≃ₐ[k] K) (x : B.EnlargedApartment) : B.EnlargedApartment :=
  (Γ.apartment σ x.1, centralGaloisMap k K G v σ x.2)

theorem enlarged_enlargedTranslatedApartmentMap
    (hv : ∀ (σ : K ≃ₐ[k] K) (t : Kˣ), IntegerValuation.order v (Units.map σ.toMonoidHom t) =
      IntegerValuation.order v t)
    (σ : K ≃ₐ[k] K) (g : rationalPoints (baseChanged k K G)) (x : B.EnlargedApartment) :
    Γ.enlarged σ (B.enlargedTranslatedApartmentMap g x) =
      B.enlargedTranslatedApartmentMap (rationalConjugate k K G σ g)
        (Γ.enlargedApartment σ x) := by
  unfold IntegerValuationBuildingData.enlargedTranslatedApartmentMap
  rw [Γ.enlarged_smul hv]
  congr 1
  exact Prod.ext (Γ.reduced_apartmentMap σ x.1) rfl

theorem enlargedApartment_vadd (σ : K ≃ₐ[k] K) (w : V B.S) (x : B.EnlargedApartment) :
    Γ.enlargedApartment σ (B.enlargedTranslation w +ᵥ x) =
      B.enlargedTranslation (Γ.cocharacter σ w) +ᵥ Γ.enlargedApartment σ x := by
  apply Prod.ext
  · change Γ.apartment σ ((Submodule.Quotient.mk w : TranslationSpace B.i) +ᵥ x.1) =
      (Submodule.Quotient.mk (Γ.cocharacter σ w) : TranslationSpace B.i) +ᵥ Γ.apartment σ x.1
    rw [AffineEquiv.map_vadd, Γ.apartment_linear]
  · change centralGaloisMap k K G v σ ((B.enlargedTranslation w).2 + x.2) =
      (B.enlargedTranslation (Γ.cocharacter σ w)).2 + centralGaloisMap k K G v σ x.2
    rw [centralGaloisMap_add, Γ.central_cocharacter]

variable {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom (baseChanged k K H).X.hom]
  {B' : IntegerValuationBuildingData v (baseChanged k K H)} (Γ' : CoefficientConjugation B')

/-- The coefficient conjugate `σ ⋆ θ = σ ∘ θ ∘ σ⁻¹` of a map of enlarged buildings. -/
def conj (σ : K ≃ₐ[k] K) (θ : B.EnlargedBuilding → B'.EnlargedBuilding) :
    B.EnlargedBuilding → B'.EnlargedBuilding :=
  fun x => Γ'.enlarged σ (θ (Γ.enlarged σ⁻¹ x))

theorem conj_mul (σ τ : K ≃ₐ[k] K) (θ : B.EnlargedBuilding → B'.EnlargedBuilding) :
    conj Γ Γ' (σ * τ) θ = conj Γ Γ' σ (conj Γ Γ' τ θ) := by
  funext x
  unfold conj
  rw [Γ'.enlarged_mul, mul_inv_rev, Γ.enlarged_mul]

theorem conj_one (θ : B.EnlargedBuilding → B'.EnlargedBuilding) : conj Γ Γ' 1 θ = θ := by
  funext x
  unfold conj
  rw [inv_one, Γ.enlarged_one, Γ'.enlarged_one]

/-- **Coefficient conjugation preserves admissibility.** If the coefficient actions are
compatible with the chart-torus squares of `f_K` (as they are for groups, tori and maps defined
over `k`), the conjugate `σ ⋆ θ` of an `f_K`-admissible map is `f_K`-admissible. -/
theorem isAdmissibleEnlargedMap_conj
    (hv : ∀ (σ : K ≃ₐ[k] K) (t : Kˣ), IntegerValuation.order v (Units.map σ.toMonoidHom t) =
      IntegerValuation.order v t)
    (f : G ⟶ H)
    (hchart : ∀ (σ : K ≃ₐ[k] K) (g : rationalPoints (baseChanged k K G))
      (h : rationalPoints (baseChanged k K H)) (φ : B.S ⟶ B'.S),
      IsChartTorusMap B B' ((GroupScheme.baseChange (algebraBaseMap k K)).map f) g h φ →
      ∃ φ' : B.S ⟶ B'.S,
        IsChartTorusMap B B' ((GroupScheme.baseChange (algebraBaseMap k K)).map f)
          (rationalConjugate k K G σ g) (rationalConjugate k K H σ h) φ' ∧
        ∀ w : V B.S, cocharacterMapReal φ' (Γ.cocharacter σ w) =
          Γ'.cocharacter σ (cocharacterMapReal φ w))
    {θ : B.EnlargedBuilding → B'.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B B' ((GroupScheme.baseChange (algebraBaseMap k K)).map f) θ)
    (σ : K ≃ₐ[k] K) :
    IsAdmissibleEnlargedMap B B' ((GroupScheme.baseChange (algebraBaseMap k K)).map f)
      (conj Γ Γ' σ θ) where
  map_smul g x := by
    unfold conj
    rw [Γ.enlarged_smul hv, hθ.map_smul, Γ'.enlarged_smul hv, rationalConjugate_map,
      ← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one]
  apartment g := by
    obtain ⟨h, φ, hsq, a, ha, hav⟩ := hθ.apartment (rationalConjugate k K G σ⁻¹ g)
    obtain ⟨φ', hsq', hφ'⟩ := hchart σ _ h φ hsq
    have hg : rationalConjugate k K G σ (rationalConjugate k K G σ⁻¹ g) = g := by
      rw [← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one]
    rw [hg] at hsq'
    refine ⟨rationalConjugate k K H σ h, φ', hsq',
      fun x => Γ'.enlargedApartment σ (a (Γ.enlargedApartment σ⁻¹ x)), ?_, ?_⟩
    · intro x
      unfold conj
      have hx := Γ.enlarged_enlargedTranslatedApartmentMap hv σ⁻¹ g x
      rw [hx, ha, Γ'.enlarged_enlargedTranslatedApartmentMap hv]
    · intro w x
      have hw : Γ.cocharacter σ (Γ.cocharacter σ⁻¹ w) = w := by
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      change Γ'.enlargedApartment σ (a (Γ.enlargedApartment σ⁻¹ (B.enlargedTranslation w +ᵥ x))) =
        B'.enlargedTranslation (cocharacterMapReal φ' w) +ᵥ
          Γ'.enlargedApartment σ (a (Γ.enlargedApartment σ⁻¹ x))
      rw [Γ.enlargedApartment_vadd, hav, Γ'.enlargedApartment_vadd, ← hφ', hw]

end CoefficientConjugation

end Conjugation

end Langlands.Geometry.Building
