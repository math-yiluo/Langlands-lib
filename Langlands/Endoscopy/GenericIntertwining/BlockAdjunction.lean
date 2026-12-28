import Langlands.Endoscopy.GenericIntertwining.TemperedPairing
import Langlands.Endoscopy.GenericIntertwining.BlockHeight
import Langlands.Representation.Classification.TemperedUnitarityProof
import Langlands.Representation.Tensor.UnitaryProof
import Langlands.Representation.Unitary.Restriction
import Langlands.Representation.Unitary.Twist

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Aubert.General
universe u v

section Pairing
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {M K : Subgroup G} {P Q : LeviParabolic M} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π τ τ' : Representation ℂ M V}

/-- Adjointness on the actual two inducing fibers by integration over a compact subgroup. -/
def IsCompactAdjoint (K : Subgroup G) (μ : Measure G) (b : InvariantPositiveForm π)
    (P Q : LeviParabolic M) (τ τ' : Representation ℂ M V)
    (J : (P.toParabolic.ind τ).IntertwiningMap (Q.toParabolic.ind τ))
    (J' : (Q.toParabolic.ind τ').IntertwiningMap (P.toParabolic.ind τ')) : Prop :=
  ∀ (f : P.toParabolic.sections τ) (g : Q.toParabolic.sections τ'),
    ∫ k in (K : Set G), b.inner (Q.toParabolic.eval _ (J f) k) (Q.toParabolic.eval _ g k) ∂μ =
      ∫ k in (K : Set G), b.inner (P.toParabolic.eval _ f k) (P.toParabolic.eval _ (J' g) k) ∂μ

variable [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
    [SFinite μ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {ι : Type*} [Fintype ι] {A : M →* Multiplicative (ι → ℤ)} {q : ℝ} {s : ι → ℂ}

theorem PairedIntegrals.compact (b : InvariantPositiveForm π) (hs : IsSmooth π)
    (hP : P.HeightData K A) (hQ : Q.HeightData K A)
    (e : τ = unramifiedTwist π A q s) (e' : τ' = unramifiedTwist π A q (fun i => -conj (s i)))
    {J : (P.toParabolic.ind τ).IntertwiningMap (Q.toParabolic.ind τ)}
    {J' : (Q.toParabolic.ind τ').IntertwiningMap (P.toParabolic.ind τ')}
    (h : PairedIntegrals K P Q τ τ' J J') : IsCompactAdjoint K μ b P Q τ τ' J J' := by
  subst τ τ'
  have hr (m : M) : conj (unramifiedCharacter A q s m : ℂ) *
      (unramifiedCharacter A q (fun i => -conj (s i)) m : ℂ) = 1 := by
    simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
      ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_neg, map_sum, map_intCast,
      Complex.conj_ofReal, neg_mul, Finset.sum_neg_distrib, neg_neg, neg_add_cancel,
      Complex.exp_zero]
  cases h with
  | of_exchange r hj hj' =>
    exact r.pairing hP.isOpen hP.compact (hP.picture π q (fun _ => s)).iwasawa
      (hQ.picture π q (fun _ => s)).iwasawa b hs (hP.open_character (q := q) s)
      (hQ.open_character (q := q) (fun i => -conj (s i))) hr hj hj'

end Pairing

namespace BlockLine
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance adjointFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance adjointFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance adjointGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance adjointGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance adjointGroupCountable (n : ℕ) : SecondCountableTopology (GeneralLinear n F.Carrier) :=
  (T₀).generalLinearSecondCountableTopology n

variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
    {d : Fin B.length → ℂ}
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "τ" => leviAction F B π

/-- The product of invariant forms on the individual blocks is invariant on the embedded Levi. -/
theorem product_positive (b : ∀ i, InvariantPositiveForm (π i).representation) :
    ∃ h : InvariantPositiveForm (τ 0), ∀ x y : ∀ i, (π i : Type (max u v)),
      h.inner (PiTensorProduct.tprod ℂ x) (PiTensorProduct.tprod ℂ y) =
        ∏ i, (b i).inner (x i) (y i) := by
  let b' : ∀ i, InvariantPositiveForm (twistedBlocks T₀ B π 0 i).representation := fun i =>
    (b i).twist ((T₀).determinantComplexPower (B.size i) 0)
      (fun g => by simp [(T₀).determinantComplexPower_zero])
  obtain ⟨h, hh⟩ := FiniteTensor.invariantPositiveForm (Fin B.length)
    (fun i => GeneralLinear (B.size i) F.Carrier) (fun i => (π i : Type (max u v)))
    (fun i => (twistedBlocks T₀ B π 0 i).representation) b'
  exact ⟨h.comp (B.leviEquiv F.Carrier).symm.toMonoidHom, hh⟩

theorem embedded_unitary (hπ : ∀ i, (π i).representation.IsIrreducible ∧
    (T₀).IsTempered (π i).representation) : IsUnitarizable (τ 0) := by
  let b := fun i => Classical.choice (glTemperedUnitarity.{u,max u v} p F T₀ (B.size i)
    (B.positive i) (π i) (π i).representation (hπ i).1 (hπ i).2)
  obtain ⟨h, _⟩ := product_positive (π := π) b
  exact ⟨h⟩

namespace Operators
variable (μ : Measure (GeneralLinear N F.Carrier)) [SFinite μ] [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ]
    (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))

theorem compact_in_chamber (b : InvariantPositiveForm (τ 0)) :
    ∃ c : ℝ, ∀ s, Chamber w c s → IsCompactAdjoint K₀ μ b P₀ Q₀
      (τ s) (τ (fun i => -conj (s i))) (X.direct s) (opposite π w Y (fun i => -conj (s i))) := by
  obtain ⟨c, hc⟩ := X.paired_in_chamber Y
  exact ⟨c, fun s hs => (hc s hs).compact b (embeddedInducing T₀ B π 0).isSmooth
    (standard_height F B) (target_height F B w) (leviAction_eq_unramifiedTwist F B π s)
    (leviAction_eq_unramifiedTwist F B π _)⟩

variable (ν w) in
theorem exists_adjoint (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      (T₀).IsTempered (π i).representation) :
    ∃ (b : InvariantPositiveForm (τ 0)) (X : Operators.{u,v} ν w π)
      (Y : Operators.{u,v} (B := A₀) ν w⁻¹ (permutedBlocks w π)),
      X.R.value 0 ≠ 0 ∧ Y.R.value 0 ≠ 0 ∧ ∃ c : ℝ, ∀ s, Chamber w c s →
        IsCompactAdjoint K₀ μ b P₀ Q₀ (τ s) (τ (fun i => -conj (s i)))
          (X.direct s) (opposite π w Y (fun i => -conj (s i))) := by
  obtain ⟨b⟩ := embedded_unitary hπ
  obtain ⟨X, Y, hx, hy, _⟩ := exists_paired.{u,v} ν w hπ
  exact ⟨b, X, Y, hx, hy, X.compact_in_chamber μ Y b⟩

end Operators
end BlockLine
end Langlands.Endoscopy.GenericIntertwining
