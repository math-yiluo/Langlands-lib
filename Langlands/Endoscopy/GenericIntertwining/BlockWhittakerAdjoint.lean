import Langlands.Endoscopy.GenericIntertwining.BlockJacquetCocycle

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Aubert.General
universe u v

/-- The scalar on the adjoint is conjugated, since the compact pairing is
conjugate linear in its first argument. -/
theorem IsCompactAdjoint.scale {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G]
    {M K : Subgroup G} {P Q : LeviParabolic M} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π τ τ' : Representation ℂ M V} {μ : Measure G} {b : InvariantPositiveForm π}
    {J : (P.toParabolic.ind τ).IntertwiningMap (Q.toParabolic.ind τ)}
    {J' : (Q.toParabolic.ind τ').IntertwiningMap (P.toParabolic.ind τ')}
    (h : IsCompactAdjoint K μ b P Q τ τ' J J') (a : ℂ) :
    IsCompactAdjoint K μ b P Q τ τ' (a • J) (conj a • J') := by
  intro f g
  let c := b.toInnerProductCore
  change (∫ k in (K : Set G), c.inner (a • Q.toParabolic.eval _ (J f) k)
    (Q.toParabolic.eval _ g k) ∂μ) = ∫ k in (K : Set G), c.inner (P.toParabolic.eval _ f k)
      (conj a • P.toParabolic.eval _ (J' g) k) ∂μ
  simp only [c.smul_left, FiniteTensor.InvariantPositiveFormProof.core_inner_smul_right,
    integral_const_mul]
  exact congrArg (conj a * ·) (h f g)

namespace BlockLine.Operators
open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance balancedFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance balancedFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance balancedGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance balancedGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance balancedCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
    (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "ref" s => (fun i => -conj (s i))

/-- Multiply the common-Levi operator by the forward local coefficient. -/
def balancedDirect (s : Fin B.length → ℂ) :
    ((standard F B).ind (τ s)).IntertwiningMap ((Q₀).toParabolic.ind (τ s)) :=
  X.gammaProduct s • X.direct s

/-- The adjoint at the reflected parameter, including the signed return in `opposite`. -/
def balancedOpposite (s : Fin B.length → ℂ) :
    ((Q₀).toParabolic.ind (τ (ref s))).IntertwiningMap ((standard F B).ind (τ (ref s))) :=
  conj (X.gammaProduct s) • opposite π w Y (ref s)

variable {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
    {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F (permutedShape B w)).ind (leviAction F (permutedShape B w) (permutedBlocks w π) s))}

/-- The two measured integral formulas before scaling and their joint
adjunction and Whittaker properties after scaling. -/
def BalancedAt
    (Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F B).ind (τ s)))
    (Ω' : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F A₀).ind (leviAction F A₀ π' s)))
    (s : Fin B.length → ℂ) : Prop :=
      PairedIntegrals K₀ P₀ Q₀ (τ s) (τ (ref s)) (X.direct s) (opposite π w Y (ref s)) ∧
      (∀ (μ : Measure (GeneralLinear N F.Carrier)) [SFinite μ] [μ.IsMulLeftInvariant]
        [IsFiniteMeasureOnCompacts μ] (b : InvariantPositiveForm (τ 0)),
        IsCompactAdjoint K₀ μ b P₀ Q₀ (τ s) (τ (ref s)) (X.balancedDirect s)
          (X.balancedOpposite Y s)) ∧
      (∀ f, (targetJacquet (ψ := ψ) π w Ω' s).val (X.balancedDirect s f) = (Ω s).val f) ∧
      (∀ g, (Ω (ref s)).val (X.balancedOpposite Y s g) =
        (targetJacquet (ψ := ψ) π w Ω' (ref s)).val g)

/-- A single chamber works for the measured integrals, both Whittaker identities
and every left invariant measure of integration on the maximal compact. -/
theorem balanced_chamber
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F A₀ π' ψ ν.val.measure (permutedDual π w ω) Ω') :
    ∃ c : ℝ, ∀ s, Chamber w c s →
      X.BalancedAt Y Ω Ω' s := by
  obtain ⟨a, ha⟩ := X.paired_in_chamber Y
  obtain ⟨b, hb⟩ := X.gamma_direct (chamberCoefficient.{u,v} F B ψ ν π w hπ ⟨ω, hω⟩ hn Ω Ω' hΩ hΩ' X)
  obtain ⟨d, hd⟩ := X.reflected_coefficient Y hπ hn hω hΩ hΩ'
  refine ⟨max a (max b d), fun s hs => ?_⟩
  have hp := ha s (hs.mono (le_max_left _ _))
  have ht := hs.mono (le_max_right _ _)
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro μ _ _ _ H
    exact (hp.compact (μ := μ) H (embeddedInducing T₀ B π 0).isSmooth
      (standard_height F B) (target_height F B w) (leviAction_eq_unramifiedTwist F B π s)
      (leviAction_eq_unramifiedTwist F B π _)).scale _
  · intro f
    change (targetJacquet (ψ := ψ) π w Ω' s).val (X.gammaProduct s • X.direct s f) = _
    rw [map_smul, smul_eq_mul]
    exact hb s (ht.mono (le_max_left _ _)) f
  · intro g
    change (Ω (ref s)).val (conj (X.gammaProduct s) • opposite π w Y (ref s) g) = _
    rw [map_smul, smul_eq_mul]
    exact hd s (ht.mono (le_max_right _ _)) g

open Filter _root_.Topology

variable (ν w) in
/-- Choose the same operators and Jacquet families for the reflected comparison
on every positive line and the Whittaker-preserving isomorphism at zero. -/
theorem exists_balanced
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation) :
    ∃ (X : Operators.{u,v} ν w π) (Y : Operators.{u,v} (B := A₀) ν w⁻¹ π'), ∃ Ω Ω',
      JacquetFamily F B π ψ ν.val.measure ω Ω ∧
      JacquetFamily F A₀ π' ψ ν.val.measure (permutedDual π w ω) Ω' ∧
      IsUnitarizable (τ 0) ∧ Function.Bijective X.jacquetValue ∧
      (∀ f, (Ω' 0).val (source F A₀ π' 0 (X.jacquetValue f)) = (Ω 0).val (source F B π 0 f)) ∧
      ∀ d, Positive w d → ∃ t : ℂ, ∀ᶠ z in 𝓝[≠] t, X.BalancedAt Y Ω Ω' (parameter d z) := by
  let := ν.val.isAddHaar
  obtain ⟨X, Y, _⟩ := exists_paired.{u,v} ν w hπ
  obtain ⟨Ω, hΩ⟩ := jacquetExistence.{u,max u v} F B π ψ ν.val.measure ω hπ hn hω
  obtain ⟨Ω', hΩ', _⟩ := X.exists_chamber hπ hn hω hΩ
  obtain ⟨c, hc⟩ := X.balanced_chamber Y hπ hn hω hΩ hΩ'
  refine ⟨X, Y, Ω, Ω', hΩ, hΩ', embedded_unitary hπ, X.jacquetValue_bijective hπ,
    X.jacquetValue_preserves hπ hn hω hΩ hΩ', fun d hd => ?_⟩
  obtain ⟨t, ht⟩ := hd.chamber c
  exact ⟨t, ht.mono fun z hz => hc _ hz⟩

end BlockLine.Operators
end Langlands.Endoscopy.GenericIntertwining
