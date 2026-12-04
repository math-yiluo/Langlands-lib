import Langlands.Group.CompactHomogeneousOrbit
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient
import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponents
import Langlands.Shimura.Unitary.HarrisUnitarySmoothQuotient
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Representation.Archimedean.ComplexDuality.UnitaryHaar

/-! # The compact stabilizer and actual Harris component coverings -/

noncomputable section

open Topology Langlands.Archimedean
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

section Archimedean

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "σ" => harrisArchimedeanInvolution n I d
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "j" => AlgebraInvolution.unitaryInclusion σ

omit [Fintype I] in
/-- The norm-one stabilizer is closed in the norm-one group. -/
theorem isClosed_harrisUnitaryCompact : IsClosed (Kc : Set G¹) := by
  have hK : IsClosed (K∞ : Set Gℝ) := by
    rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  have hj : Continuous j := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  exact hK.preimage hj

omit [Fintype I] in
private theorem harrisUnitaryCompact_mem_definite (a : G¹) (ha : a ∈ Kc) (i : I) :
    (a.val : M) i ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have h := congrFun (((σ).mem_unitary_iff a.val).mp a.property) i
  let u := (a.val : M) i
  let J := signatureMatrix n (n - 1)
  change u * (signatureMatrix n (if i = d then n - 1 else n) * star u *
    signatureMatrix n (if i = d then n - 1 else n)) = 1 at h
  by_cases hi : i = d
  · subst i
    simp only [↓reduceIte] at h
    have hc : u * J = J * u := harrisKInfinity_commute n I d ha
    have hJ : J * J = 1 := signatureMatrix_sq n (n - 1)
    have he : J * u * J = u := by rw [← hc, mul_assoc, hJ, mul_one]
    calc
      u * star u = (J * u * J) * star u * (J * J) := by rw [he, hJ, mul_one]
      _ = J * (u * (J * star u * J)) * J := by simp only [mul_assoc]
      _ = 1 := by rw [h, mul_one, hJ]
  · simp only [hi, ↓reduceIte, signatureMatrix_self, one_mul, mul_one] at h
    exact h

/-- The norm-one domain is locally compact Hausdorff. -/
theorem harrisUnitaryDomain_locallyCompact_t2 :
    LocallyCompactSpace (HarrisUnitaryDomain n I d) ∧ T2Space (HarrisUnitaryDomain n I d) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  let : LocallyCompactSpace G¹ :=
    (IsClosedEmbedding.subtypeVal (isClosed_harrisUnitaryGroup n I d)).locallyCompactSpace
  let : IsClosed (Kc : Set G¹) := isClosed_harrisUnitaryCompact
  exact ⟨inferInstance, inferInstance⟩

end Archimedean

namespace PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.QuotientIntegration

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)
  (S : CMHarrisCompactComponents D C U)

local notation "Kc" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "X₁" => HarrisUnitaryDomain n (E →+* ℝ) C.distinguished
local notation "Δ" a => cmHarrisComponentLattice D C U (S.archimedean a) (S.finiteAdelic a)
local notation "Q" a => CMHarrisComponentQuotient D C U (S.archimedean a) (S.finiteAdelic a)

/-- On each supplied covering, the fibers are torsors for the actual lattice action. -/
theorem isQuotientCoveringMap_cmHarrisComponent (a : S.index) :
    IsQuotientCoveringMap (Quotient.mk'' : X₁ → Q a) (Δ a) := by
  let : CompactSpace Kc := compactSpace_harrisUnitaryCompact n (E →+* ℝ) C.distinguished
  let : DiscreteTopology (Δ a) := S.discrete a
  let : IsMulTorsionFree (Δ a) :=
    cmHarrisComponentLattice_torsionFree D C U (S.archimedean a) (S.finiteAdelic a)
  exact isQuotientCoveringMap_of_compact_stabilizer (Δ a) Kc (S.covering a)

omit [IsScalarTower E F A] in
/-- Each actual component quotient is compact Hausdorff. -/
theorem cmHarrisComponentQuotient_compact_t2 (a : S.index) :
    CompactSpace (Q a) ∧ T2Space (Q a) := by
  let : CompactSpace Kc := compactSpace_harrisUnitaryCompact n (E →+* ℝ) C.distinguished
  let : DiscreteTopology (Δ a) := S.discrete a
  let : CompactSpace (LeftQuotient (Δ a)) := S.compact a
  exact ⟨compactSpace_homogeneousOrbit (Δ a) Kc, t2Space_homogeneousOrbit (Δ a) Kc⟩

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
