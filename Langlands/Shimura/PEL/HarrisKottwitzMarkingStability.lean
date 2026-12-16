import Langlands.Shimura.PEL.HarrisKottwitzMarkingCrystal
import Langlands.Shimura.PEL.HarrisKottwitzPeriodFrobenius

/-! # Dieudonné stability and the period equation for the marked lattice -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}

namespace VirtualDatum.CrystalFrame

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {d : ℕ} {U : FrobeniusExtension.{0} p d}
variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B}
  {Δ : VirtualDieudonne p k}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
variable {δ : D.rationalInvolution.Points U.field.Carrier}
  {action₀ : A →ₐ[ℚ] End0 B} {π : End0 B} {μ : Hom0 B (Y.dual P)}
  (e : CrystalFrame (C := C) U B Y Δ δ action₀ π μ)

open CrystalPeriod
variable (Dat : HarrisKottwitzPrimeLocalDatum D C p)
local notation "Λ" => periodReference U Dat
local notation "F" => (M).rationalFrobenius
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "Φ" => virtualPhi U δ
local notation "pull" => Δ.pull p k B B

/-- Conditions on a full marked lattice used for realization and transport. -/
structure LatticeStability : Prop where
  full : Submodule.IsLattice QW (e.lattice Dat)
  frobenius : ∀ z ∈ e.lattice Dat, F z ∈ e.lattice Dat
  verschiebung : ∀ z ∈ e.lattice Dat, (M).rationalVerschiebung z ∈ e.lattice Dat
  order : ∀ a ∈ Dat.order, ∀ z ∈ e.lattice Dat, pull (action₀ a).asHom z ∈ e.lattice Dat
  period : (F)^[d] '' (e.lattice Dat : Set S) = pull π.asHom '' (e.lattice Dat : Set S)

private theorem reference_order (a : A) (ha : a ∈ Dat.order) (x : V) (hx : x ∈ Λ) :
    (1 ⊗ₜ[ℚ] a : V) * x ∈ Λ := by
  let i := IsScalarTower.toAlgHom ℚ ℚ_[p] J
  let f := AlgebraInvolution.changeCoefficients (A := A) i
  refine Submodule.span_induction (p := fun x _ => (1 ⊗ₜ[ℚ] a : V) * x ∈ Λ) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z,hz,rfl⟩
    refine Submodule.subset_span ⟨_,Dat.order_mul_mem_lattice a ha z hz, ?_⟩
    change f (_ * z) = _ * f z
    rw [map_mul, show f (1 ⊗ₜ[ℚ] a) = (1 ⊗ₜ[ℚ] a : V) by
      unfold f; rw [AlgebraInvolution.changeCoefficients_tmul, map_one]]
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [mul_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu

/-- The rational period equality on a pair of vectors identifies the
integrality tests via the corresponding Witt Frobenius power. -/
theorem lattice_period_iff (u v : S) (h : (F)^[d] u = pull π.asHom v) :
    u ∈ e.lattice Dat ↔ v ∈ e.lattice Dat := by
  have hs (x : V) (n : ℕ) : e.η ((Φ)^[n] x) ((F)^[n] u) = (σ)^[n] (e.η x u) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', e.phi, ih]
  have hσ (z : QW) (n : ℕ) : (σ)^[n] z ∈ (algebraMap W QW).range ↔ z ∈ (algebraMap W QW).range := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', sigma_integral, ih]
  have eq (x : V) : e.η x v = (σ)^[d] (e.η x u) := by
    rw [← hs, h, e.descent]
  refine ⟨fun hu x hx => ?_, fun hv x hx => ?_⟩
  · rw [eq, hσ]; exact hu x hx
  · rw [← hσ _ d, ← eq]; exact hv x hx

/-- Dieudonné bounds in the period coordinates suffice for realization.
The period image equality uses only the comparison and surjectivity. -/
theorem lattice_stability (hμ : Y.IsRationalPolarization P μ)
    (hπ : Function.Surjective (pull π.asHom))
    (hb : ∀ x ∈ Λ, (p : J) • Φ x ∈ Λ ∧ ∃ y ∈ Λ, Φ y = x) :
    e.LatticeStability Dat := by
  refine ⟨(e.lattice_spec Dat hμ).full, ?_, ?_, ?_, ?_⟩
  · intro z hz x hx
    obtain ⟨y,hy,rfl⟩ := (hb x hx).2
    rw [e.phi, sigma_integral]
    exact hz _ hy
  · intro z hz x hx
    have h := hz _ (hb x hx).1
    rw [e.smul, map_natCast, LinearMap.smul_apply] at h
    rw [← sigma_integral, ← e.phi, (M).rationalFV, map_smul]
    exact h
  · intro a ha z hz x hx
    rw [← e.action]
    exact hz _ (reference_order Dat a ha x hx)
  · apply Set.Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      obtain ⟨v,hv⟩ := hπ ((F)^[d] u)
      exact ⟨v,(e.lattice_period_iff Dat u v hv.symm).mp hu,hv⟩
    · rintro _ ⟨v,hv,rfl⟩
      have hF : Function.Surjective (F) := (crystalF M).surjective
      obtain ⟨u,hu⟩ := hF.iterate d (pull π.asHom v)
      exact ⟨u,(e.lattice_period_iff Dat u v hu).mpr hv,hu⟩

end VirtualDatum.CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
