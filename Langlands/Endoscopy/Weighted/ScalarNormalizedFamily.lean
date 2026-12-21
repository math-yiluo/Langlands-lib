import Langlands.Endoscopy.Weighted.ScalarRationalPinned
import Langlands.Endoscopy.Weighted.StandardLocal
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof
import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormBaseChange

/-! # Normalized local Lie families after scalar extension -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj TensorProduct ValuativeRel

namespace Langlands.Endoscopy.Weighted
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

namespace LocalLieFamily
open GroupScheme.GaloisPointComparison

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsAlgebraic F K] [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
  [Algebra F (SeparableClosure K)] [Algebra (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F K (SeparableClosure K)]
  [Algebra.IsAlgebraic (SeparableClosure F) (SeparableClosure K)]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi π ρ S} (U : LocalLieFamily C e)
  (hC : C.Integral)
  (hπ : ∀ τ : Gal(SeparableClosure K/K), ∃ σ : Gal(SeparableClosure F/F),
    (∀ x, τ (algebraMap (SeparableClosure F) (SeparableClosure K) x) =
      algebraMap (SeparableClosure F) (SeparableClosure K) (σ x)) ∧ π'.proj τ = π.proj σ)

local notation "E" => SeparableClosure F
local notation "L" => SeparableClosure K
local notation "Q" => LocalLevi.scalarExtension C hC hπ

/-- Copy the integral pinned scales to the corresponding simple roots. -/
def scalarScale : (ScalarPinning.extend K L C.P).base.support → ℤ :=
  fun a => U.c ((ScalarPinning.simple K L C.P).symm a)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra.IsAlgebraic F K]
  [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K] in
theorem scalarScale_simple (a : C.P.base.support) :
    U.scalarScale (K := K) (ScalarPinning.simple K L C.P a) = U.c a :=
  congrArg U.c ((ScalarPinning.simple K L C.P).symm_apply_apply a)

theorem scalarScale_invariant : RationalPinned.Invariant (Q).P (U.scalarScale (K := K)) := by
  intro τ a b hab
  obtain ⟨σ, hσ, -⟩ := hπ τ
  obtain ⟨a, rfl⟩ := (ScalarPinning.simple K L C.P).surjective a
  obtain ⟨b, rfl⟩ := (ScalarPinning.simple K L C.P).surjective b
  rw [scalarScale_simple, scalarScale_simple]
  exact U.invariant σ a b ((ScalarPinning.index σ τ hσ C.P a.val).trans hab)

private theorem exists_normalized_scale (hG : IsQuasiSplit C.G) (hM : IsQuasiSplit C.M)
    (hI : C.Integral) (c : C.P.base.support → ℤ) (hc : RationalPinned.Invariant C.P c)
    (hu : ∀ a, IsUnit (c a : E)) (hv : ∀ a, IsUnit (c a : 𝓀[F])) :
    ∃ W : LocalLieFamily C e, W.c = c ∧ W.Normalized := by
  obtain ⟨W, hw, hs⟩ := (localLieFamily C e).assemble C e
    (rationalPinned π ρ S C.M C.P C.L) (leviHeightStatement π ρ S C.M C.P C.L e) c hc hu
  exact ⟨W, hw, hG, hM, ⟨hI, hw.symm ▸ hv⟩, hs⟩

/-- A normalized local family with the original scales exists on the extended
Levi as soon as the extended pinning is integral. -/
theorem exists_scalar_normalized [Algebra 𝓀[F] 𝓀[K]]
    (hU : U.Normalized) (hI : (Q).Integral) :
    ∃ U' : LocalLieFamily (Q) e, U'.Normalized ∧
      ∀ a, U.c a = U'.c (ScalarPinning.simple K L C.P a) := by
  have hu (a : (Q).P.base.support) : IsUnit (U.scalarScale (K := K) a : L) := by
    simpa only [map_intCast, scalarScale] using
      (U.units ((ScalarPinning.simple K L C.P).symm a)).map (algebraMap E L)
  have hv (a : (Q).P.base.support) : IsUnit (U.scalarScale (K := K) a : 𝓀[K]) := by
    simpa only [map_intCast, scalarScale] using
      (hU.integral.units ((ScalarPinning.simple K L C.P).symm a)).map (algebraMap 𝓀[F] 𝓀[K])
  obtain ⟨W, hw, hW⟩ := exists_normalized_scale (C := Q) (e := e)
    (hU.ambient.baseChange_of_algebraicExtension (K := K))
    (hU.levi.baseChange_of_algebraicExtension (K := K)) hI
    (U.scalarScale (K := K)) (U.scalarScale_invariant hC hπ) hu hv
  exact ⟨W, hW, fun a => by rw [hw, scalarScale_simple]⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
