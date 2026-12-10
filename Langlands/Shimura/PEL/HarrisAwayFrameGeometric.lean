import Langlands.Shimura.PEL.HarrisAwayFrameScale
import Langlands.AbelianScheme.Tate.WeilPrimeScalarLatticeGeometric
import Langlands.Algebra.PadicLatticeAlmostAll

/-! # Away Weil frames at geometric points from `ℓ`-adic frames at all retained places -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v w

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Algebra.PadicLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

local notation "ι[" ℓ "]" => TensorProduct.mk ℚ ℚ_[ℓ] V 1

/-- **Full lattices agree at almost all primes.** Two full lattices of a rational vector space
have the same `ℤ_ℓ`-span for every prime `ℓ` outside a finite set. -/
theorem exists_padicSpan_eq (L M : Submodule ℤ V) [hL : Submodule.IsLattice ℚ L]
    [hM : Submodule.IsLattice ℚ M] :
    ∃ d : ℕ, 0 < d ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ d →
      padicSpan ℓ (ι[ℓ]) L = padicSpan ℓ (ι[ℓ]) M := by
  obtain ⟨d₁, hd₁, h₁⟩ := exists_nsmul_le_of_fg L hM.fg
  obtain ⟨d₂, hd₂, h₂⟩ := exists_nsmul_le_of_fg M hL.fg
  refine ⟨d₁ * d₂, Nat.mul_pos hd₁ hd₂, fun ℓ _ hℓ => le_antisymm ?_ ?_⟩
  · exact padicSpan_le_of_nsmul_le ℓ _ d₂ (fun h => hℓ (h.mul_left d₁)) h₂
  · exact padicSpan_le_of_nsmul_le ℓ _ d₁ (fun h => hℓ (h.mul_right d₂)) h₁

/-- The lattice spanned by a finite basis is full. -/
theorem isLattice_span_basis {κ : Type*} [Finite κ] (b : Module.Basis κ ℚ V) :
    Submodule.IsLattice ℚ (Submodule.span ℤ (Set.range b)) where
  fg := Submodule.fg_span (Set.finite_range b)
  span_eq_top := by
    rw [eq_top_iff, ← b.span_eq]
    exact Submodule.span_mono Submodule.subset_span

end Langlands.Algebra.PadicLattice

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

/-- Almost every retained place lies over a prime not dividing a given positive integer. -/
theorem eventually_not_dvd_placePrime (p d : ℕ) (hd : 0 < d) :
    ∀ᶠ v : PrimeToFinitePlace p in cofinite, ¬ (placePrime p v : ℕ) ∣ d := by
  have hinj : Function.Injective fun v : PrimeToFinitePlace p => (placePrime p v : ℕ) :=
    fun v w h => Subtype.ext (Equiv.injective _ (Subtype.ext h))
  rw [Filter.eventually_cofinite]
  refine ((Nat.divisors d).finite_toSet.preimage hinj.injOn).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, not_not] at hv
  simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
  exact ⟨hv, hd.ne'⟩

end Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Global.PrimeToFiniteAdeleCoordinates Langlands.AbelianScheme Langlands.Shimura.PEL
open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Algebra.PadicLattice

namespace AwayFrameFamily

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
  (P : Prerequisites.{u}) (W : DualWitness X)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S) (pol : X ⟶ W.dual P)
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End X)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V) (p : ℕ) {κ : Type*} [Fintype κ] (b : Module.Basis κ ℚ V)

local notation "T" => Over.mk t
local notation "PrimeFrame[" ℓ "]" => PrimeWeilHom0Frame ℓ P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility T (Rationalization.ofHom pol) B i V ψ
local notation "ι[" ℓ "]" => TensorProduct.mk ℚ ℚ_[ℓ] V 1

/-- The away frame family at a geometric point at which the rational prime below every retained
place of `PrimeToFiniteAdeles p` is nonzero (for prime `p` these are exactly the primes other
than `p`), attached to `ℓ`-adic frames at all retained places that carry the `ℤ_ℓ`-span of a
full lattice `L` onto the integral Tate module at almost every place. The twist trivializations are the
geometric ones; the reference form is nondegenerate, nonzero and integral on `L`, and the
homomorphism to the dual is a polarization that is a prime-to-`ℓ` quasi-isogeny at almost
every place. -/
def geometric (hΩ : ∀ v : PrimeToFinitePlace p, ((placePrime p v : ℕ) : Ω) ≠ 0)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeFrame[(placePrime p v : ℕ)])
    (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    (integral : ∀ᶠ v in cofinite, ∀ x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.toGrp T (placePrime p v) ↔
      x ∈ padicSpan (placePrime p v : ℕ) (ι[(placePrime p v : ℕ)]) L)
    [FiniteDimensional ℚ V] (hψ : ψ.Nondegenerate) (hψ₀ : ψ ≠ 0)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : W.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol)) :
    AwayFrameFamily p P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
      compatibility T (Rationalization.ofHom pol) B i V ψ b :=
  haveI := isLattice_span_basis b
  ofFrames p b frame
    (by
      obtain ⟨d, hd, heq⟩ := exists_padicSpan_eq L (Submodule.span ℤ (Set.range b))
      filter_upwards [integral, eventually_not_dvd_placePrime p d hd] with v h₁ h₂
      rw [← heq _ h₂]
      exact h₁)
    (fun v => TateTwist.geometricPrimeTwistTrivializationOfNeZero (placePrime p v : ℕ) Ω (hΩ v))
    hψ₀
    (by
      obtain ⟨d, hd, heq⟩ := exists_padicSpan_eq L (Submodule.span ℤ (Set.range b))
      obtain ⟨d', hd', hdual⟩ := exists_padicSpan_selfDual ψ hψ L hint
      filter_upwards [eventually_not_dvd_placePrime p d hd,
        eventually_not_dvd_placePrime p d' hd'] with v h₁ h₂
      rw [← heq _ h₁]
      exact hdual _ h₂)
    (by
      filter_upwards [hiso] with v hv
      exact (geometricPrimeWeilFormOfNeZero_properties P W compatibility (placePrime p v : ℕ) t
        (hΩ v) pol hpol hv).2.2)

/-- The away Weil frame at a geometric point assembled from `ℓ`-adic frames at all retained
places, as in `geometric`. -/
def geometricAwayFrame (hp : p ≠ 0) {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (hΩ : ∀ v : PrimeToFinitePlace p, ((placePrime p v : ℕ) : Ω) ≠ 0)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeFrame[(placePrime p v : ℕ)])
    (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    (integral : ∀ᶠ v in cofinite, ∀ x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.toGrp T (placePrime p v) ↔
      x ∈ padicSpan (placePrime p v : ℕ) (ι[(placePrime p v : ℕ)]) L)
    [FiniteDimensional ℚ V] (hψ : ψ.Nondegenerate) (hψ₀ : ψ ≠ 0)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : W.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol)) :
    AwayWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
      compatibility T (Rationalization.ofHom pol) B i V ψ :=
  (geometric P W compatibility t pol B i V ψ p (Module.finBasis ℚ V) hΩ frame L integral hψ hψ₀
    hint hpol hiso).assemble hAway hp

/-- The `ℓ`-adic coordinates of the geometric away frame are the given `ℓ`-adic frames. -/
theorem tateEval_geometricAwayFrame (hp : p ≠ 0) {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (hΩ : ∀ v : PrimeToFinitePlace p, ((placePrime p v : ℕ) : Ω) ≠ 0)
    (frame : ∀ v : PrimeToFinitePlace p, PrimeFrame[(placePrime p v : ℕ)])
    (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    (integral : ∀ᶠ v in cofinite, ∀ x, (frame v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.toGrp T (placePrime p v) ↔
      x ∈ padicSpan (placePrime p v : ℕ) (ι[(placePrime p v : ℕ)]) L)
    [FiniteDimensional ℚ V] (hψ : ψ.Nondegenerate) (hψ₀ : ψ ≠ 0)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : W.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))
    (v : PrimeToFinitePlace p) (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    GroupScheme.Tate.AwayPlace.tateEval X.toGrp T p v
        ((geometricAwayFrame P W compatibility t pol B i V ψ p hp hAway hΩ frame L integral hψ hψ₀
          hint hpol hiso).1 x) =
      (frame v).1 (padicEvalTensor p v x) :=
  tateEval_assemble hAway _ hp v x

end AwayFrameFamily

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
