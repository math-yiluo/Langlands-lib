import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteCharacterFiniteProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteCharacterSmoothProof
import Langlands.GroupScheme.Torus.DiscreteGaloisFiniteFactorizationProof
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleRestriction

/-! # Persistence of rational torus characters in prescribed degrees -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.TorusOrders
open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "Ω" => SeparableClosure F
local notation "ρ" => characterLattice.galoisRepresentation F Ω T

theorem exists_period (hT : IsTorus T.toGrp) :
    ∃ m : ℕ, 0 < m ∧ ∀ σ : Ω ≃ₐ[F] Ω, (ρ σ) ^ m = 1 := by
  have := multiplicativeTypeAbsoluteCharacterFinite F T hT.isMultiplicativeType
  obtain ⟨L, hfin, hgal, r, hr⟩ := discreteGaloisFiniteFactorization F _ ρ
    (multiplicativeTypeAbsoluteCharacterSmooth F T hT.isMultiplicativeType)
  refine ⟨Nat.card (L ≃ₐ[F] L), Nat.card_pos, fun σ => ?_⟩
  rw [← hr]
  change (r (σ.restrictNormal L)) ^ Nat.card (L ≃ₐ[F] L) = 1
  rw [← map_pow, pow_card_eq_one', map_one]

/-- A common positive period for the absolute Galois action on geometric characters. -/
def characterPeriod (hT : IsTorus T.toGrp) : ℕ := (exists_period T hT).choose

theorem characterPeriod_pos (hT : IsTorus T.toGrp) : 0 < characterPeriod T hT :=
  (exists_period T hT).choose_spec.1

variable (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  [Algebra E (SeparableClosure F)] [IsScalarTower F E (SeparableClosure F)]

private theorem exists_restriction (σ : Ω ≃ₐ[F] Ω) :
    ∃ τ : Ω ≃ₐ[E] Ω, τ.restrictScalars F = σ ^ Module.finrank F E := by
  let s := σ ^ Module.finrank F E
  have hr : s.restrictNormal E = 1 := by
    change AlgEquiv.restrictNormalHom E (σ ^ Module.finrank F E) = 1
    rw [map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have hc (x : E) : s (algebraMap E Ω x) = algebraMap E Ω x := by
    rw [← s.restrictNormal_commutes E x, hr]
    rfl
  exact ⟨{ s.toRingEquiv with commutes' := hc }, AlgEquiv.ext fun _ => rfl⟩

variable [IsAffineHom T.X.hom]

/-- No additional rational characters appear if the degree is one modulo
the period of the geometric character action. -/
theorem surjective (hT : IsTorus T.toGrp)
    (hn : Module.finrank F E ≡ 1 [MOD characterPeriod T hT]) :
    Function.Surjective (rationalCharacters.baseChange (G := T.toGrp) (algebraBaseMap F E)) := by
  change Function.Surjective (characterLattice.baseChange (algebraBaseMap F E) T)
  intro χ
  let U := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T
  let e := characterTowerEquiv F E Ω T
  let ψ := e.symm (characterLattice.baseChange (algebraBaseMap E Ω) U χ)
  have fixed : ψ ∈ (ρ).invariants := by
    intro σ
    obtain ⟨τ, hτ⟩ := exists_restriction E σ
    have he : ρ (τ.restrictScalars F) = ρ σ := by
      have hpos : 0 < Module.finrank F E := Module.finrank_pos
      obtain ⟨k, hk⟩ := hn.symm.dvd'
      have hp : (ρ σ) ^ characterPeriod T hT = 1 := (exists_period T hT).choose_spec.2 σ
      rw [hτ, map_pow, show Module.finrank F E = 1 + characterPeriod T hT * k by omega,
        pow_add, pow_one, pow_mul, hp, one_pow, mul_one]
    rw [← he]
    apply e.injective
    rw [characterTowerEquiv_galoisRepresentation, show e ψ = _ from e.apply_symm_apply _,
      characterLattice.galoisRepresentation_baseChange]
  obtain ⟨φ, hφ⟩ := (galoisInvariantLattices F Ω T).1.2 ⟨ψ, fixed⟩
  have hh : characterLattice.baseChange (algebraBaseMap F Ω) T φ = ψ :=
    congrArg Subtype.val hφ
  refine ⟨φ, ?_⟩
  apply characterLattice.algebraBaseChange_injective E Ω U
  apply e.symm.injective
  change e.symm _ = ψ
  rw [← hh]
  exact StarActionFiniteStage.towerCharacterOf_baseChange
    (algebraBaseMap F E) (algebraBaseMap E Ω) (algebraBaseMap F Ω)
    (algebraBaseMap_comp_algebraBaseMap F E Ω) T φ

end Langlands.Endoscopy.Weighted.TorusOrders
