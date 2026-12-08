import Langlands.AbelianScheme.Tate.WeilPrimeAdjunction
import Langlands.AbelianScheme.Tate.WeilPrimeLocalizedIso
import Langlands.AbelianScheme.Tate.WeilRationalPolarizationAlternationProof
import Langlands.AbelianScheme.Tate.WeilPrimeRationalPolarizationNondegeneracyProof
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.Tate.PrimeTwistNormalization
import Langlands.AlgebraicGeometry.Picard.FiniteWeilAlternationProof
import Mathlib.Algebra.Module.Lattice

/-!
# The self-dual geometric prime Tate lattice in scalar Weil coordinates
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard

universe u

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
  (P : Prerequisites.{u}) (W : DualWitness X)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk s
local notation "DX" => W.dual P
local notation "V" => Tate.PrimeAdic.Rational X T p
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage X.toGrp T p
local notation "tₚ" => TateTwist.primeTwistTrivialization p (TateTwist.geometricPrimeTwistTrivialization p Ω)
local notation "weilline" => primeRationalWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility T p

/-- The scalar Weil form given by an actual homomorphism to the dual and the
integral geometric twist trivialization. -/
def geometricPrimeWeilForm (μ : X ⟶ DX) : LinearMap.BilinForm ℚ_[p] V :=
  primeScalarWeilForm P W compatibility T p (Rationalization.ofHom μ) tₚ

set_option maxHeartbeats 650000 in
/-- The geometric scalar Weil form of a polarization invertible at `p` is
alternating and nondegenerate, and the geometric prime lattice is self-dual. -/
theorem geometricPrimeWeilForm_properties (μ : X ⟶ DX) (hμ : W.IsPolarization P μ)
    (hiso : IsPrimeToPQuasiIsogeny p (homToHomP p μ))
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤))) :
    let b := geometricPrimeWeilForm P W compatibility p s μ
    b.IsAlt ∧ b.Nondegenerate ∧
      ∀ y : V, y ∈ Λ ↔ ∀ x ∈ Λ, b y x ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
  let b := geometricPrimeWeilForm P W compatibility p s μ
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
      W.inverseBundle W.evaluation μ hμ Ω s p
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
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
    have h := primeRationalWeilAlongHom0BilinearMap_selfDual_of_homP P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      W.hasDual W.geometry W.inverseBundle W.evaluation compatibility P.square P.universality
      p hu s (homToHomP p μ) hiso y
    change (∀ x : Tate.PrimeAdic.Integral X T p,
      weilline f (Tate.PrimeAdic.toRational X T p x) y ∈
        LinearMap.range (TateTwist.toRational Γ((Over.mk s).left, ⊤) p)) ↔ y ∈ Λ at h
    rw [hf] at h
    refine h.symm.trans (forall_congr' fun x => ?_)
    exact TateTwist.mem_primeTwist_integralImage_iff p
      (TateTwist.geometricPrimeTwistTrivialization p Ω) _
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

omit [QuasiSeparatedSpace S] [CharZero Ω] in
/-- At a geometric point, the integral prime Tate image is a full lattice. -/
theorem geometricPrimeTateImage_isLattice (g : ℕ) (hg : X.HasRelativeDimension g)
    (hp : IsUnit (p : Γ(S, ⊤))) : Submodule.IsLattice ℚ_[p] Λ := by
  obtain ⟨h, _, _⟩ := Tate.PrimeAdic.geometricPrimeAdicRank S X g hg p hp Ω s
  let : Module.Finite ℤ_[p] (Tate.PrimeAdic.Integral X T p) := Module.Finite.equiv h.some
  refine ⟨Submodule.fg_range (GroupScheme.Tate.PrimeAdic.toRational X.toGrp T p), ?_⟩
  apply eq_top_iff.mpr
  intro y hy
  clear hy
  let L := Submodule.span ℚ_[p] (Λ : Set V)
  change y ∈ L
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    have hx : Tate.PrimeAdic.toRational X T p x ∈ L := Submodule.subset_span ⟨x, rfl⟩
    change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x ∈ L at hx
    have ha := L.smul_mem a hx
    change (a * 1) ⊗ₜ[ℤ_[p]] x ∈ L at ha
    rwa [mul_one] at ha
  | add y z hy hz => exact L.add_mem hy hz

end Langlands.AbelianScheme.PolarizedFiniteLevel
