import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace

/-! # Clozel's twisted trace on the isotypic components for the Harris division group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Topology
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [FiniteDimensional F A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Hd" => AdelicGroupPoints F Gd
local notation "L2d" => Lp ℂ 2 (canonicalMeasure F Gd)
set_option hygiene false in
local notation "Rd" => canonicalL2BoundedRightAction hG

include D in
omit [NumberField E] [IsScalarTower E F A] [Algebra E (Adeles F)]
  [IsScalarTower E F (Adeles F)] [FiniteDimensional F A] in
private theorem division_nontrivial' : Nontrivial A :=
  Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)

/-- Clozel's twist `I_θ φ = φ ∘ θ⁻¹` on the canonical `L²` of the Harris division group, as a
linear isometric equivalence. -/
def divisionCanonicalTwistIsometry (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd) :
    L2d ≃ₗᵢ[ℂ] L2d := by
  let : Nontrivial A := division_nontrivial' D
  let : (Measure.haar : Measure (normOneSubgroup F Gd)).IsMulRightInvariant :=
    normOneHaarRightInvariant F Gd hG.smooth hG.connectedSpace
  exact canonicalTwistIsometry F Gd hG (divisionAdelicInvolutionContinuous D)
    (divisionAdelicInvolution_mem_normOneSubgroup_iff D)
    (divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff D hdiv)
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D)
    (measurePreserving_divisionNormOneQuotientInvolution_symm D)

/-- Clozel's twist intertwines right translation by `g` with right translation by `θ g`. -/
theorem divisionCanonicalTwistIsometry_rightAction (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (g : Hd) (φ : L2d) :
    divisionCanonicalTwistIsometry D hdiv hG (Rd g φ) =
      Rd (divisionAdelicInvolutionContinuous D g) (divisionCanonicalTwistIsometry D hdiv hG φ) := by
  let : Nontrivial A := division_nontrivial' D
  let : (Measure.haar : Measure (normOneSubgroup F Gd)).IsMulRightInvariant :=
    normOneHaarRightInvariant F Gd hG.smooth hG.connectedSpace
  exact canonicalTwistIsometry_rightAction F Gd hG (divisionAdelicInvolutionContinuous D)
    (divisionAdelicInvolution_mem_normOneSubgroup_iff D)
    (divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff D hdiv)
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D)
    (measurePreserving_divisionNormOneQuotientInvolution_symm D) g φ

/-- **Clozel (4.18) for the Harris division group, with isotypic components.** The right
regular representation on the canonical `L²` of the division group is a Hilbert sum of
irreducible invariant subspaces `A` with finite multiplicities. Clozel's twist permutes its
isotypic components `C(b)` by a map `τ` of the classes, and for every smooth compactly
supported test `f` the trace of `R(f) ∘ I_θ` is the sum, over the classes fixed by `τ`, of the
traces of the compressions of `R(f) ∘ I_θ` to `C(b)`. -/
theorem divisionCanonicalTwistedTrace_hasSum_isotypic (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (f : Hd → ℂ) (hf : IsAdelicTestFunction F Gd f)
    (hfI : Integrable f (Measure.haar : Measure Hd)) :
    ∃ (Aset : Set (Submodule ℂ L2d)) (hA : ∀ P ∈ Aset, IsIrreducibleInvariantSubspace Rd P),
      IsHilbertSum ℂ (fun P : Aset => ↥P.val) (fun P => P.val.subtypeₗᵢ) ∧
      (∀ P ∈ Aset, ∀ hP : (∀ g, ∀ x ∈ P, Rd g x ∈ P),
        {Q : Submodule ℂ L2d | Q ∈ Aset ∧ UnitarilyEquivalentSubspaces Rd P Q hP}.Finite) ∧
      ∃ hClosed : ∀ b, IsClosed (unitaryIsotypicComponent Rd hA b : Set L2d),
      ∃ τ : Quotient (irreducibleUnitarySetoid Rd hA) → Quotient (irreducibleUnitarySetoid Rd hA),
        (∀ b, twistImage (divisionCanonicalTwistIsometry D hdiv hG)
            (unitaryIsotypicComponent Rd hA b) = unitaryIsotypicComponent Rd hA (τ b)) ∧
        letI (b : Quotient (irreducibleUnitarySetoid Rd hA)) :
            CompleteSpace (unitaryIsotypicComponent Rd hA b) := (hClosed b).completeSpace_coe
        IsHilbertSum ℂ (fun b => ↥(unitaryIsotypicComponent Rd hA b))
            (fun b => (unitaryIsotypicComponent Rd hA b).subtypeₗᵢ) ∧
          HasSum (fun b : {b // τ b = b} =>
              operatorTrace (summandCompression (unitaryIsotypicComponent Rd hA b.1)
                (divisionCanonicalTwistedIntegratedAction D hdiv hG f hfI)))
            (operatorTrace (divisionCanonicalTwistedIntegratedAction D hdiv hG f hfI)) := by
  let : Nontrivial A := division_nontrivial' D
  let : Algebra.IsCentral F A := D.central
  let : (Measure.haar : Measure (normOneSubgroup F Gd)).IsMulRightInvariant :=
    normOneHaarRightInvariant F Gd hG.smooth hG.connectedSpace
  have hX : CompactSpace (CanonicalQuotient F Gd) :=
    (divisionAlgebraUnitsCompactQuotient F A hdiv hG).2.1
  have htr := (divisionCanonicalTwistedTraceExpansion D hdiv hG f hf hfI).1
  exact canonicalTwistedIntegratedAction_hasSum_isotypic F Gd hG
    (divisionAdelicInvolutionContinuous D)
    (divisionAdelicInvolution_mem_normOneSubgroup_iff D)
    (divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff D hdiv)
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D)
    (measurePreserving_divisionNormOneQuotientInvolution_symm D) hX f hfI htr

end Langlands.Shimura.HarrisClozel
