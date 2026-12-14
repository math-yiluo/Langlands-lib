import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoubleDegree
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicBundleSymmetry
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoLemmas
import Langlands.AlgebraicGeometry.Picard.RosatiMultiplierPositivityReduction

/-! # Complex absolute values of rational polarized similitudes -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u
namespace Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AbelianVariety Langlands.AbelianVariety.FrobeniusWeil

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : AbelianScheme (Spec (.of k))} (P : Prerequisites.{u}) (W : DualWitness A)

/-- The duality data for the Rosati involution associated to the chosen dual witness. -/
def DualWitness.rosatiData : Rosati.DualData A :=
  ⟨W.hasDual, W.geometry, W.inverseBundle, W.evaluation⟩

include P in
private theorem rosatiInputs : Rosati.Prerequisites.{u} :=
  ⟨P.preservation, P.composition, P.unitCoherence, P.associativity, P.comparison,
    P.symmetry, P.stability, P.square, P.universality⟩

local notation "R" => rosatiInputs P
local notation "D" => W.rosatiData

/-- Over an algebraically closed field the diagonal bundle presents twice a polarization. -/
theorem DualWitness.double_amplePresentation (μ : A ⟶ W.dual P) (hμ : W.IsPolarization P μ) :
    Nonempty (AmpleMumfordIsogeny.AmpleMumfordPresentation R k A D (2 • μ)) := by
  let s := 𝟙 (Spec (.of k))
  let L := poincareDiagonalBundle A W.hasDual (groupHom μ).hom.hom
  let i := pullback.fst A.X.hom s
  have hL : ((LineBundle.pullback i).obj L).IsAmple := by
    have h := poincareDiagonal_isAmple_of_fieldPresentation P k ((baseChange s).obj A)
      (W.pullback P s) (dualBaseChangeMap A W.hasDual P.universality s (groupHom μ).hom.hom)
      (hμ.2 k s)
    exact h.of_iso ((LineBundle.forget _).mapIso
      (poincareDiagonalBaseChangeIso P.universality s A W.hasDual (groupHom μ).hom.hom))
  have h : L.IsAmple := (hL.pullback_of_isAffineHom (inv i)).of_iso
    ((LineBundle.forget _).mapIso (LineBundle.pullbackCompEqIso (inv i) i (IsIso.inv_hom_id i) L ≪≫
      (LineBundle.pullbackId _).app L))
  obtain ⟨M, evM, N, evN, he⟩ := polarizationDiagonalMumford P.preservation
    P.square P.universality P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability _ A W.hasDual W.geometry
    W.inverseBundle W.evaluation μ hμ
  exact ⟨⟨L, M, evM, N, evN, h, he.symm⟩⟩

/-- Every complex root of the rational minimal polynomial of a polarized similitude
has squared absolute value equal to its multiplier. -/
theorem DualWitness.normSq_eq_of_rationalPullback (pol : Hom0 A (W.dual P))
    (hpol : ∃ (d : ℕ) (μ : A ⟶ W.dual P), 0 < d ∧ W.IsPolarization P μ ∧
      homToHom0 μ = (d : ℚ) • pol)
    (π : End0 A) (hint : IsIntegral ℚ π) (q : ℚ)
    (hq : W.rationalPullback P W π.asHom pol = q • pol)
    (z : ℂ) (hz : aeval z (minpoly ℚ π) = 0) : Complex.normSq z = q := by
  obtain ⟨d, μ, _, hμ, hd⟩ := hpol
  obtain ⟨hm⟩ := W.double_amplePresentation P μ hμ
  let lam := 2 • μ
  have hadd : (D).Additivity R := fieldDualSchemeMapAdditivity P.preservation P.stability
    k A A W.hasDual W.hasDual
  have hinv : Rosati.HasRationalInverse R D lam := IsIsogeny.isIso_rationalization_of_localRing hm.isIsogeny
  have : IsIso ((rationalization (Scheme.Spec.obj (Opposite.op (CommRingCat.of k)))).map lam) := hinv
  have hp : W.rationalPullback P W π.asHom (homToHom0 lam) = q • homToHom0 lam := by
    have he : homToHom0 lam = (2 * (d : ℚ)) • pol := by
      rw [mul_smul, ← hd, two_smul]
      simp only [lam, two_smul, map_add]
    rw [he, W.rationalPullback_smul, hq, smul_comm]
  have hrel : Rosati.involution R D hadd lam π * π = algebraMap ℚ (End0 A) q := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Rosati.involution_mul_self_of_pullback R D hadd lam π q hp
  obtain ⟨ℓ, _, hℓ⟩ := exists_prime_ne_zero k
  exact PositiveFormSimilitude.normSq_eq_of_involution_mul_self
    (Rosati.involution R D hadd lam) (Rosati.involution_mul R D hadd lam) (closureTraceLinear A ℓ)
    (fun a ha => RosatiTrace.trace_involution_mul_self_pos R k A D hadd lam ℓ hℓ hm a ha)
    hint hrel hz

end Langlands.AbelianScheme.PolarizedFiniteLevel
