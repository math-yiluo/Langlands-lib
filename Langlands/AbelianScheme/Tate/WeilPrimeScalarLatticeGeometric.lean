import Langlands.AbelianScheme.Tate.WeilPrimeScalarLattice
import Langlands.AbelianScheme.Tate.WeilPrimeIntegralPerfectnessGeometric

/-!
# The self-dual geometric prime Tate lattice in scalar Weil coordinates, in every characteristic
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false

universe u

namespace Langlands.TateTwist

variable (p : ℕ) [Fact p.Prime]

/-- An integral trivialization of the prime twist on the global sections of an algebraically
closed geometric point at which `p` is nonzero. -/
def geometricPrimeTwistTrivializationOfNeZero (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (hp : (p : Ω) ≠ 0) : ℤ_[p] ≃ₗ[ℤ_[p]] Integral Γ(Spec (.of Ω), ⊤) p := by
  let F := Γ(Spec (.of Ω), ⊤)
  let e : F ≃+* Ω := (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv
  letI : Field F := (e.toMulEquiv.isField (Field.toIsField Ω)).toField
  letI : IsAlgClosed F := Langlands.FieldTheory.isAlgClosed_of_ringEquiv F e.symm
  have hp' : (p : F) ≠ 0 := by
    intro h
    apply hp
    rw [← map_natCast e, h, map_zero]
  exact Classical.choice (integralRankOne F p inferInstance hp')

end Langlands.TateTwist

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
  (P : Prerequisites.{u}) (W : DualWitness X)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (s : Spec (.of Ω) ⟶ S) (hp : (p : Ω) ≠ 0)

local notation "T" => Over.mk s
local notation "DX" => W.dual P
local notation "V" => Tate.PrimeAdic.Rational X T p
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage X.toGrp T p
local notation "tₚ" => TateTwist.primeTwistTrivialization p
  (TateTwist.geometricPrimeTwistTrivializationOfNeZero p Ω hp)
local notation "weilline" => primeRationalWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility T p

/-- The scalar Weil form given by an actual homomorphism to the dual and an integral
geometric twist trivialization, at a geometric point where `p` is nonzero. -/
def geometricPrimeWeilFormOfNeZero (μ : X ⟶ DX) : LinearMap.BilinForm ℚ_[p] V :=
  primeScalarWeilForm P W compatibility T p (Rationalization.ofHom μ) tₚ

set_option maxHeartbeats 650000 in
/-- At a geometric point of any characteristic where `p` is nonzero, the geometric scalar
Weil form of a polarization invertible at `p` is alternating and nondegenerate, and the
geometric prime lattice is self-dual. -/
theorem geometricPrimeWeilFormOfNeZero_properties (μ : X ⟶ DX) (hμ : W.IsPolarization P μ)
    (hiso : IsPrimeToPQuasiIsogeny p (homToHomP p μ)) :
    let b := geometricPrimeWeilFormOfNeZero P W compatibility p s hp μ
    b.IsAlt ∧ b.Nondegenerate ∧
      ∀ y : V, y ∈ Λ ↔ ∀ x ∈ Λ, b y x ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
  let b := geometricPrimeWeilFormOfNeZero P W compatibility p s hp μ
  let w := weilline (Rationalization.ofHom μ)
  have hw (x y : V) : b x y = (tₚ).symm (w x y) := rfl
  have hform := primeRationalWeilAlongHom0BilinearMap_ofHom P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility T p μ
  change w = _ at hform
  have haltw : w.IsAlt := by
    rw [hform]
    exact primeRationalWeilAlongPolarization_isAlt
      P.preservation P.square P.universality P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability compatibility relativeFiniteWeilAlternation W.hasDual
      W.geometry W.inverseBundle W.evaluation T μ hμ p
  have hndw : w.Nondegenerate := by
    rw [hform]
    exact primeRationalPolarizationWeilNondegeneracy
      P.preservation P.square P.universality P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability compatibility S X W.hasDual W.geometry
      W.inverseBundle W.evaluation μ hμ Ω s p hp
  have halt : b.IsAlt := fun x => (hw x x).trans (by rw [haltw x, map_zero])
  have hnd : b.Nondegenerate := by
    constructor
    · intro x hx
      apply hndw.1
      intro y
      apply (tₚ).symm.injective
      rw [← hw, map_zero]
      exact hx y
    · intro y hy
      apply hndw.2
      intro x
      apply (tₚ).symm.injective
      rw [← hw, map_zero]
      exact hy x
  have hdual (y : V) : y ∈ Λ ↔
      ∀ x : Tate.PrimeAdic.Integral X T p,
        b (Tate.PrimeAdic.toRational X T p x) y ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
    let f := homPToHom0 p X DX (homToHomP p μ)
    have hf : f = Rationalization.ofHom μ := homPToHom0_homToHomP p μ
    have h := primeRationalWeilAlongHom0BilinearMap_selfDual_of_homP_of_ne_zero P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      W.hasDual W.inverseBundle W.evaluation compatibility p P.square P.universality W.geometry
      s hp (homToHomP p μ) hiso y
    change (∀ x : Tate.PrimeAdic.Integral X T p,
      weilline f (Tate.PrimeAdic.toRational X T p x) y ∈
        LinearMap.range (TateTwist.toRational Γ((Over.mk s).left, ⊤) p)) ↔ y ∈ Λ at h
    rw [hf] at h
    refine h.symm.trans (forall_congr' fun x => ?_)
    exact TateTwist.mem_primeTwist_integralImage_iff p
      (TateTwist.geometricPrimeTwistTrivializationOfNeZero p Ω hp) _
  refine ⟨halt, hnd, fun y => (hdual y).trans ?_⟩
  have hswap (x : V) :
      b x y ∈ (algebraMap ℤ_[p] ℚ_[p]).range ↔ b y x ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
    rw [← halt.neg_eq x y]
    exact (algebraMap ℤ_[p] ℚ_[p]).range.neg_mem_iff.symm
  constructor
  · intro h x
    rintro ⟨z, rfl⟩
    exact (hswap _).mp (h z)
  · intro h x
    exact (hswap _).mpr (h _ ⟨x, rfl⟩)

end Langlands.AbelianScheme.PolarizedFiniteLevel
