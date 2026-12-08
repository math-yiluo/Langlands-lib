import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMultiplierOneModel
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzUnitaryLieTransfer

/-! # The finite-vector Lie action of multiplier-one constituents -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.L2Factorization Langlands.TraceFormula.IsotypicTrace
open scoped Classical

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "Gᵤ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "e" => harrisNormOneMultiplierOneChart D C

private local instance : Fintype I := Fintype.ofFinite I

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))

local notation "V" => Lp ℂ 2 ν
local notation "αU" => quotientMultiplierOneAction D.rationalInvolution μH ν hν

variable [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (β : HarrisUnitaryGroup n (E →+* ℝ) C.distinguished →* (X →L[ℂ] X))

local notation "K" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "βK" => (linearRepresentation β).comp
  (harrisUnitaryCompact n (E →+* ℝ) C.distinguished).subtype
local notation "Xfin" => (FiniteVectors.subrepresentation βK).toSubmodule

/-- The finite-vector Lie and admissibility properties needed of the
matrix action of a multiplier-one constituent. -/
def HasMultiplierOneDifferential : Prop :=
  ∃ π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ Xfin,
    IsAdmissibleGKModule βK ∧
      (harrisUnitaryStabilizerPair n I C.distinguished).IsGKModule
        (FiniteVectors.subrepresentation βK).toRepresentation π ∧
      ∀ (γ : ℝ → Gᵤ) (Y : HarrisUnitaryLieAlgebra n I), IsHarrisUnitaryTangent γ Y →
        ∀ x : Xfin, HasDerivAt (fun t => β (γ t) (x : X)) (π Y x : X) 0

set_option maxHeartbeats 1000000 in
/-- An irreducible multiplier-one subrepresentation at finite level has
an isometric realization inside a compact matrix unitary quotient. -/
theorem exists_multiplierOneUnitaryModel (hJ : IsCompact (J : Set Gf))
    (hβ : ∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y)
    (hIrr : IsTopologicallyIrreducible β)
    (S : X →ₗᵢ[ℂ] V)
    (hS : ∀ (a : (U).toSubgroup) (x : X), S (β (e a) x) = αU a (S x))
    (hSJ : ∀ x : X, S x ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) :
    ∃ B : Subgroup Gᵤ, ∃ (_ : DiscreteTopology B) (_ : CompactSpace (LeftQuotient B))
        (L : HarrisUnitaryQuotientL2 n I C.distinguished B) (H : Submodule ℂ (Lp ℂ 2 L.measure)),
      IsClosed (H : Set (Lp ℂ 2 L.measure)) ∧ H ≠ ⊥ ∧
      (∀ g v, v ∈ H → L.rightAction g v ∈ H) ∧
      (∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H → IsClosed (T : Set (Lp ℂ 2 L.measure)) →
        (∀ g v, v ∈ T → L.rightAction g v ∈ T) → T = ⊥ ∨ T = H) ∧
      ∃ u : X ≃ₗᵢ[ℂ] H, ∀ g x, (u (β g x) : Lp ℂ 2 L.measure) = L.rightAction g (u x) := by
  let : Nontrivial X := hIrr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hxS : S x ≠ 0 := fun h => hx (S.injective (h.trans S.map_zero.symm))
  obtain ⟨Δ, hΔ, hcomp, L, R, hR₀, hR⟩ := exists_multiplierOneMatrixIntertwiner
    D C μH ν hν J hJ (S x) (hSJ x) hxS
  let : DiscreteTopology Δ := hΔ
  let : CompactSpace (LeftQuotient Δ) := hcomp
  let Amap := R.comp S.toContinuousLinearMap
  have hAmap (g : Gᵤ) (v : X) : Amap (β g v) = L.rightAction g (Amap v) := by
    let a := (e).symm g
    have ha : e a = g := (e).apply_symm_apply g
    change R (S (β g v)) = L.rightAction g (R (S v))
    rw [← ha, hS, hR]
  let Z : Submodule ℂ X := ⊤
  let : CompleteSpace Z := (isClosed_univ : IsClosed (Set.univ : Set X)).completeSpace_coe
  let hZ : ∀ g v, v ∈ Z → β g v ∈ Z := fun _ _ _ => Submodule.mem_top
  have hZIrr (T : Submodule ℂ X) (_ : T ≤ Z) (hc : IsClosed (T : Set X))
      (hT : ∀ g v, v ∈ T → β g v ∈ T) : T = ⊥ ∨ T = Z := hIrr.2 T hc hT
  obtain ⟨j, hj⟩ := exists_linearIsometry_intertwining β L.rightAction hβ L.inner_preserving
    Z hZ hZIrr Amap hAmap (w := x) Submodule.mem_top hR₀
  let H := LinearMap.range j.toLinearMap
  let b : Z ≃ₗᵢ[ℂ] X := ⟨Submodule.topEquiv, fun _ => rfl⟩
  let u := b.symm.trans (linearIsometryRangeEquiv j)
  exact ⟨Δ, hΔ, hcomp, L, H, isClosed_range_linearIsometry j,
    range_linearIsometry_ne_bot j (show Z ≠ ⊥ from top_ne_bot),
    range_linearIsometry_invariant j hj, range_linearIsometry_irreducible hZIrr j hj,
    u, fun g v => hj g (b.symm v)⟩

/-- An irreducible multiplier-one subrepresentation of the finite-level
Hilbert space inherits the differential of a matrix quotient constituent. -/
theorem hasMultiplierOneDifferential_of_levelFixed (hJ : IsCompact (J : Set Gf))
    (hβ : ∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y)
    (hIrr : IsTopologicallyIrreducible β)
    (S : X →ₗᵢ[ℂ] V)
    (hS : ∀ (a : (U).toSubgroup) (x : X), S (β (e a) x) = αU a (S x))
    (hSJ : ∀ x : X, S x ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) :
    HasMultiplierOneDifferential D C β := by
  obtain ⟨Δ, hΔ, hcomp, L, H, hHc, hH₀, hHi, hHirr, u, hu'⟩ :=
    exists_multiplierOneUnitaryModel D C μH ν hν J β hJ hβ hIrr S hS hSJ
  let : DiscreteTopology Δ := hΔ
  let : CompactSpace (LeftQuotient Δ) := hcomp
  let : CompleteSpace H := hHc.completeSpace_coe
  have hu (g : Gᵤ) (v : X) : u (β g v) = constituentAction L H hHi g (u v) :=
    Subtype.ext (hu' g v)
  let hn := D.rank_gt_one
  refine ⟨transportedUnitaryConstituentLie L H hHi hH₀ hHirr hn β u hu,
    isAdmissibleGKModule_of_unitaryConstituentEquiv L H hHi hH₀ hHirr β u hu,
    isGKModule_transportedUnitaryConstituentLie L H hHi hH₀ hHirr hn β u hu, ?_⟩
  intro γ Y hγ v
  exact hasDerivAt_transportedUnitaryConstituentLie L H hHi hH₀ hHirr hn β u hu hγ v

end Langlands.Shimura.KottwitzGlobal
