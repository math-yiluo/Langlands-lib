import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import WeilConjectures.RingTheory.InertiaIndEtale

noncomputable section

universe u

open scoped Pointwise

namespace Langlands.Henniart.Laumon

section Quotient

variable {B : Type u} [CommRing B] (Q : Ideal B) [Q.IsMaximal]

/-- Reduction from the localization at a maximal ideal to the quotient by that ideal. -/
def atPrimeQuotient : Localization.AtPrime Q →+* B ⧸ Q :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal Q (Localization.AtPrime Q)).symm.toRingHom.comp
    (IsLocalRing.residue (Localization.AtPrime Q))

@[simp]
theorem atPrimeQuotient_algebraMap (b : B) :
    atPrimeQuotient Q (algebraMap _ (Localization.AtPrime Q) b) = Ideal.Quotient.mk Q b :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal Q
    (Localization.AtPrime Q)).symm_apply_apply (Ideal.Quotient.mk Q b)

instance : IsLocalHom (atPrimeQuotient Q) := by
  let e := IsLocalization.AtPrime.equivQuotMaximalIdeal Q (Localization.AtPrime Q)
  refine ⟨fun a ha ↦ (IsLocalRing.residue_ne_zero_iff_isUnit a).mp ?_⟩
  intro h
  apply ha.ne_zero
  exact (congrArg (fun x : IsLocalRing.ResidueField (Localization.AtPrime Q) ↦ e.symm x) h).trans
    e.symm.map_zero

end Quotient

section Inertia

variable {R K Ω : Type u} [CommRing R] [Field K] [Field Ω] [Algebra R K]
  [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]

variable (Q Q' : Ideal (integralClosure R Ω)) [Q.IsMaximal] [Q'.IsMaximal]

attribute [local instance] Ideal.Quotient.field

/-- The lift on rings of the geometric point over `Q` to the strict henselian neighbourhood. -/
def inertiaClosedLift : Ideal.inertiaInvariants K Q →ₐ[R] AlgebraicClosure ((integralClosure R Ω) ⧸ Q) where
  toRingHom := (algebraMap ((integralClosure R Ω) ⧸ Q) _).comp
    ((atPrimeQuotient Q).comp (Ideal.inertiaInvariants K Q).val.toRingHom)
  commutes' r := by
    change algebraMap ((integralClosure R Ω) ⧸ Q) (AlgebraicClosure ((integralClosure R Ω) ⧸ Q))
      (atPrimeQuotient Q (algebraMap R (Localization.AtPrime Q) r)) = _
    rw [IsScalarTower.algebraMap_apply R (integralClosure R Ω) (Localization.AtPrime Q), atPrimeQuotient_algebraMap]
    rfl

instance : IsLocalHom (inertiaClosedLift (K := K) Q).toRingHom := by
  change IsLocalHom ((algebraMap ((integralClosure R Ω) ⧸ Q) (AlgebraicClosure ((integralClosure R Ω) ⧸ Q))).comp
    ((atPrimeQuotient Q).comp (Ideal.inertiaInvariants K Q).val.toRingHom))
  have : IsLocalHom ((atPrimeQuotient Q).comp (Ideal.inertiaInvariants K Q).val.toRingHom) :=
    RingHom.isLocalHom_comp _ _
  have : IsLocalHom (algebraMap (integralClosure R Ω ⧸ Q)
      (AlgebraicClosure (integralClosure R Ω ⧸ Q))) :=
    ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h ↦ ha.ne_zero (by rw [h, map_zero])⟩
  exact RingHom.isLocalHom_comp _ _

variable (τ : Gal(Ω/K)) (hτ : Q' = τ • Q)

omit [Q.IsMaximal] [Q'.IsMaximal] in
include hτ in
private theorem comap_smul_eq :
    Q = Q'.comap (MulSemiringAction.toRingHom Gal(Ω/K) (integralClosure R Ω) τ) := by
  ext b
  change b ∈ Q ↔ τ • b ∈ Q'
  rw [hτ, Ideal.smul_mem_pointwise_smul_iff]

/-- The map of localizations induced by the Galois action on the places. -/
private def conjugateAtPrime : Localization.AtPrime Q →+* Localization.AtPrime Q' :=
  Localization.localRingHom Q Q' (MulSemiringAction.toRingHom Gal(Ω/K) (integralClosure R Ω) τ)
    (comap_smul_eq Q Q' τ hτ)

private theorem conjugateAtPrime_algebraMap (b : (integralClosure R Ω)) :
    conjugateAtPrime Q Q' τ hτ (algebraMap _ (Localization.AtPrime Q) b) =
      algebraMap _ (Localization.AtPrime Q') (τ • b) :=
  Localization.localRingHom_to_map _ _ _ _ _

private theorem atPrimeToField_conjugateAtPrime (x : Localization.AtPrime Q) :
    Ideal.atPrimeToField Q' (conjugateAtPrime Q Q' τ hτ x) =
      τ (Ideal.atPrimeToField Q x) := by
  have h : (Ideal.atPrimeToField Q').comp (conjugateAtPrime Q Q' τ hτ) =
      τ.toRingHom.comp (Ideal.atPrimeToField Q) := by
    refine IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun b ↦ ?_)
    simp only [RingHom.comp_apply, conjugateAtPrime_algebraMap, Ideal.atPrimeToField_algebraMap]
    rfl
  exact RingHom.congr_fun h x

/-- Galois transport of the inertia-invariant local rings at conjugate places. -/
def conjugateInertiaNeighbourhood : Ideal.inertiaInvariants K Q →ₐ[R] Ideal.inertiaInvariants K Q' where
  toRingHom := ((conjugateAtPrime Q Q' τ hτ).comp
    (Ideal.inertiaInvariants K Q).val.toRingHom).codRestrict
      (Ideal.inertiaInvariants K Q') fun a ↦ by
        apply Ideal.mem_inertiaInvariants.2
        intro σ hσ
        apply Ideal.injective_atPrimeToField Q'
        rw [Ideal.atPrimeToField_atPrimeMap]
        change σ (Ideal.atPrimeToField Q' (conjugateAtPrime Q Q' τ hτ (a : Localization.AtPrime Q))) = _
        rw [atPrimeToField_conjugateAtPrime]
        rw [hτ, Ideal.inertia_smul, Subgroup.mem_map] at hσ
        obtain ⟨ρ, hρ, hρσ⟩ := hσ
        change MulAut.conj τ ρ = σ at hρσ
        rw [← hρσ, MulAut.conj_apply]
        change τ (ρ (τ.symm (τ (Ideal.inertiaInvariantsToField K Q a)))) = _
        rw [AlgEquiv.symm_apply_apply, Ideal.inertiaInvariantsToField_fixed K Q a hρ]
        exact (atPrimeToField_conjugateAtPrime Q Q' τ hτ a).symm
  commutes' r := by
    apply Subtype.ext
    change conjugateAtPrime Q Q' τ hτ (algebraMap R (Localization.AtPrime Q) r) =
      algebraMap R (Localization.AtPrime Q') r
    rw [IsScalarTower.algebraMap_apply R (integralClosure R Ω) (Localization.AtPrime Q),
      IsScalarTower.algebraMap_apply R (integralClosure R Ω) (Localization.AtPrime Q'), conjugateAtPrime_algebraMap]
    congr 1
    exact Subtype.ext (by
      change τ (algebraMap R Ω r) = _
      rw [IsScalarTower.algebraMap_apply R K Ω, AlgEquiv.commutes]
      exact (IsScalarTower.algebraMap_apply R K Ω r).symm)

/-- The Galois transport on the local rings agrees with the action in the separable closure. -/
theorem inertiaInvariantsToField_conjugate (a : Ideal.inertiaInvariants K Q) :
    Ideal.inertiaInvariantsToField K Q' (conjugateInertiaNeighbourhood Q Q' τ hτ a) =
      τ (Ideal.inertiaInvariantsToField K Q a) :=
  atPrimeToField_conjugateAtPrime Q Q' τ hτ a

/-- A lift of the Galois action on the residue fields intertwines the closed point lifts. -/
theorem inertiaClosedLift_conjugate
    (τ' : AlgebraicClosure ((integralClosure R Ω) ⧸ Q) ≃ₐ[R] AlgebraicClosure ((integralClosure R Ω) ⧸ Q'))
    (hτ' : ∀ b : (integralClosure R Ω), τ' (algebraMap ((integralClosure R Ω) ⧸ Q) _ (Ideal.Quotient.mk Q b)) =
      algebraMap ((integralClosure R Ω) ⧸ Q') _ (Ideal.Quotient.mk Q' (τ • b)))
    (a : Ideal.inertiaInvariants K Q) :
    inertiaClosedLift (K := K) Q' (conjugateInertiaNeighbourhood Q Q' τ hτ a) =
      τ' (inertiaClosedLift (K := K) Q a) := by
  let r := (algebraMap ((integralClosure R Ω) ⧸ Q) (AlgebraicClosure ((integralClosure R Ω) ⧸ Q))).comp (atPrimeQuotient Q)
  let r' := (algebraMap ((integralClosure R Ω) ⧸ Q') (AlgebraicClosure ((integralClosure R Ω) ⧸ Q'))).comp (atPrimeQuotient Q')
  have h : r'.comp (conjugateAtPrime Q Q' τ hτ) = τ'.toRingHom.comp r := by
    refine IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun b ↦ ?_)
    simp only [r, r', RingHom.comp_apply, conjugateAtPrime_algebraMap, atPrimeQuotient_algebraMap]
    exact (hτ' b).symm
  exact RingHom.congr_fun h (a : Localization.AtPrime Q)

end Inertia

end Langlands.Henniart.Laumon
