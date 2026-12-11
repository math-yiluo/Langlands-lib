import Langlands.Algebra.PadicLatticeDescent
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegerOrder
import Langlands.Shimura.PEL.IntegralPairing

/-! # An integral reference lattice with the prescribed completion at `p` -/

noncomputable section

open NumberField
open scoped BigOperators Pointwise TensorProduct
open Langlands.Algebra.PadicLattice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

private theorem exists_pairingDenominator_isPadicUnit
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (p : ℕ) [Fact p.Prime] (B : LinearMap.BilinForm ℚ V)
    (M : Submodule ℤ V) [Submodule.IsLattice ℚ M]
    (hB : ∀ x y : M, ‖(B x y : ℚ_[p])‖ ≤ 1) :
    ∃ d : ℕ, d ≠ 0 ∧ IsUnit (d : ℤ_[p]) ∧
      ∀ x y : M, IsLocalization.IsInteger ℤ ((d : ℤ) • B x y) := by
  classical
  let : Module.Free ℤ M := Submodule.IsLattice.free ℚ M
  let : Module.Finite ℤ M :=
    Module.Finite.of_fg (Submodule.IsLattice.fg (A := ℚ))
  let b := Module.finBasis ℤ M
  let r (i : Fin (Module.finrank ℤ M) × Fin (Module.finrank ℤ M)) := B (b i.1) (b i.2)
  let d : ℕ := ∏ i, (r i).den
  have hd : d ≠ 0 := (Finset.prod_pos fun i _ => (r i).den_pos).ne'
  have hdUnit : IsUnit (d : ℤ_[p]) := by
    rw [show (d : ℤ_[p]) = ∏ i, ((r i).den : ℤ_[p]) from Nat.cast_prod _ _,
      IsUnit.prod_univ_iff]
    exact fun i => PadicInt.isUnit_den (r i) (hB (b i.1) (b i.2))
  refine ⟨d, hd, hdUnit, ?_⟩
  let F : M →ₗ[ℤ] M →ₗ[ℤ] ℚ := (d : ℤ) • (B.restrictScalars₁₂ ℤ ℤ).domRestrict₁₂ M M
  let Z := (Algebra.linearMap ℤ ℚ).range
  have hb (i j : Fin (Module.finrank ℤ M)) : F (b i) (b j) ∈ Z := by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ (i, j))
    change IsLocalization.IsInteger ℤ ((d : ℤ) • r (i, j))
    refine ⟨(m : ℤ) * (r (i, j)).num, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, Int.cast_natCast]
    have he : (d : ℚ) * r (i, j) = (m : ℚ) * (r (i, j) * (r (i, j)).den) := by
      change d = (r (i, j)).den * m at hm
      rw [hm, Nat.cast_mul]
      ring
    rw [he, Rat.mul_den_eq_num]
    simp
  intro x y
  change F x y ∈ Z
  rw [← b.sum_repr x, ← b.sum_repr y, LinearMap.map_sum₂]
  refine Z.sum_mem fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum]
  refine Z.smul_mem _ (Z.sum_mem fun j _ => ?_)
  rw [map_smul]
  exact Z.smul_mem _ (hb i j)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)

/-- The rational algebra map into the local algebra at `p`. -/
abbrev rationalToPadic : A →ₐ[ℚ] ℚ_[p] ⊗[ℚ] A :=
  Algebra.TensorProduct.includeRight

private theorem span_range_rationalToPadic :
    Submodule.span ℚ_[p] (Set.range (rationalToPadic (p := p) (A := A))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let S := Submodule.span ℚ_[p] (Set.range (rationalToPadic (p := p) (A := A)))
  exact TensorProduct.inductionOn (motive := fun z => z ∈ S) z
    (fun s a => by
      have he : s ⊗ₜ[ℚ] a = s • rationalToPadic (p := p) a := by
        change s ⊗ₜ[ℚ] a = s • ((1 : ℚ_[p]) ⊗ₜ[ℚ] a)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he]
      exact S.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
    (fun _ _ hz hw => S.add_mem hz hw)

private theorem exists_referenceLattice :
    ∃ M : Submodule ℤ A,
      Submodule.IsLattice ℚ M ∧
      padicSpan p rationalToPadic.toLinearMap M = Dat.lattice ∧
      Dat.integerOrder ≤ PEL.latticeStabilizer M ∧
      ∀ x y : M, IsLocalization.IsInteger ℤ (D.harrisHodgePELForm C x y) := by
  let f : A →ₐ[ℚ] ℚ_[p] ⊗[ℚ] A := rationalToPadic
  let : Submodule.IsLattice ℚ_[p] Dat.lattice := ⟨Dat.lattice_fg, Dat.lattice_span⟩
  obtain ⟨q, hM, hspan⟩ := exists_integralLattice_of_padicSpan p f.toLinearMap
    Dat.integerOrder.toSubmodule span_range_rationalToPadic Dat.lattice
  let M := (q • Dat.integerOrder.toSubmodule) ⊓
    (Dat.lattice.restrictScalars ℤ).comap (f.toLinearMap.restrictScalars ℤ)
  let : Submodule.IsLattice ℚ M := hM
  have hStable : Dat.integerOrder ≤ PEL.latticeStabilizer M := by
    intro a ha x hx
    change x ∈ q • Dat.integerOrder.toSubmodule ∧ f x ∈ Dat.lattice at hx
    change a * x ∈ q • Dat.integerOrder.toSubmodule ∧ f (a * x) ∈ Dat.lattice
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx.1
      refine ⟨a * y, Dat.integerOrder.mul_mem ha hy, ?_⟩
      change (q : ℚ) • (a * y) = a * ((q : ℚ) • y)
      exact (mul_smul_comm (q : ℚ) a y).symm
    · rw [map_mul]
      exact Dat.order_mul_mem_lattice a (Dat.integerOrder_le ha) (f x) hx.2
  let B := D.harrisHodgePELForm C
  have hNorm (x y : M) : ‖(B x y : ℚ_[p])‖ ≤ 1 := by
    have hx : f x ∈ Dat.lattice := x.prop.2
    have hy : f y ∈ Dat.lattice := y.prop.2
    obtain ⟨z, hz⟩ := (Dat.lattice_selfDual (f x)).mp hx (f y) hy
    change algebraMap ℤ_[p] ℚ_[p] z =
      D.harrisHodgePELFormBaseChange C ℚ_[p] ((1 : ℚ_[p]) ⊗ₜ[ℚ] (x : A))
        ((1 : ℚ_[p]) ⊗ₜ[ℚ] (y : A)) at hz
    rw [D.harrisHodgePELFormBaseChange_tmul, mul_one, mul_one] at hz
    change ‖algebraMap ℚ ℚ_[p] (B x y)‖ ≤ 1
    rw [← hz]
    exact z.prop
  obtain ⟨d, hd, ⟨u, hu⟩, hDen⟩ := exists_pairingDenominator_isPadicUnit p B M hNorm
  let t : ℚˣ := Units.mk0 (d : ℚ) (by exact_mod_cast hd)
  let M' := t • M
  have hmap (x : A) : f (t • x) = u • f x := by
    change f ((d : ℚ) • x) = (u : ℤ_[p]) • f x
    rw [hu, Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  have hSpan' : padicSpan p f.toLinearMap M' = padicSpan p f.toLinearMap M := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      change f (t • y) ∈ padicSpan p f.toLinearMap M
      rw [hmap]
      exact (padicSpan p f.toLinearMap M).smul_mem (u : ℤ_[p])
        (Submodule.subset_span ⟨y, hy, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      have h : f (t • x) ∈ padicSpan p f.toLinearMap M' :=
        Submodule.subset_span ⟨t • x, ⟨x, hx, rfl⟩, rfl⟩
      rw [hmap] at h
      exact inv_smul_smul u (f x) ▸ (padicSpan p f.toLinearMap M').smul_mem
        ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) h
  have hStable' : Dat.integerOrder ≤ PEL.latticeStabilizer M' := by
    rintro a ha _ ⟨x, hx, rfl⟩
    refine ⟨a * x, hStable ha x hx, ?_⟩
    change (t : ℚ) • (a * x) = a * ((t : ℚ) • x)
    exact (mul_smul_comm (t : ℚ) a x).symm
  refine ⟨M', Submodule.IsLattice.smul ℚ M t, hSpan'.trans hspan, hStable', ?_⟩
  rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
  change IsLocalization.IsInteger ℤ (B ((d : ℚ) • x) ((d : ℚ) • y))
  rw [LinearMap.map_smul₂, map_smul,
    ← Int.cast_natCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  exact IsLocalization.isInteger_smul (hDen ⟨x, hx⟩ ⟨y, hy⟩)

/-- A reference lattice for the datum: a full lattice in `A`, preserved by left multiplication
by the integer order, on which the rational Harris trace form takes integer values. The
constructions built on the reference lattice use only these three properties. -/
class ReferenceLattice : Type where
  /-- The reference lattice. -/
  lattice : Submodule ℤ A
  /-- The reference lattice is a full lattice. -/
  isLattice : Submodule.IsLattice ℚ lattice
  /-- The integer order preserves the reference lattice. -/
  integerOrder_le : Dat.integerOrder ≤ PEL.latticeStabilizer lattice
  /-- The rational Harris trace form is integral on the reference lattice. -/
  isInteger : ∀ x y : lattice, IsLocalization.IsInteger ℤ (D.harrisHodgePELForm C x y)

/-- The default reference lattice: a full lattice preserved by the integer order, with integer
trace form and with the lattice of the datum as its `p`-adic span. It is the instance used
whenever no other reference lattice is supplied. -/
instance (priority := low) defaultReferenceLattice : Dat.ReferenceLattice where
  lattice := Dat.exists_referenceLattice.choose
  isLattice := Dat.exists_referenceLattice.choose_spec.1
  integerOrder_le := Dat.exists_referenceLattice.choose_spec.2.2.1
  isInteger := Dat.exists_referenceLattice.choose_spec.2.2.2

section Reference

variable [Dat.ReferenceLattice]

/-- The reference lattice supplied by the `ReferenceLattice` instance. -/
def referenceLattice : Submodule ℤ A :=
  ReferenceLattice.lattice (Dat := Dat)

instance referenceLattice_isLattice : Submodule.IsLattice ℚ Dat.referenceLattice :=
  ReferenceLattice.isLattice

theorem integerOrder_le_referenceLatticeStabilizer :
    Dat.integerOrder ≤ PEL.latticeStabilizer Dat.referenceLattice :=
  ReferenceLattice.integerOrder_le

theorem referenceLattice_isInteger (x y : Dat.referenceLattice) :
    IsLocalization.IsInteger ℤ (D.harrisHodgePELForm C x y) :=
  ReferenceLattice.isInteger x y

/-- The integer restriction of the rational Harris trace form on the reference lattice. -/
def referenceLatticePairing : LinearMap.BilinForm ℤ Dat.referenceLattice :=
  PEL.integerPairing (D.harrisHodgePELForm C) _ Dat.referenceLattice_isInteger

@[simp] theorem referenceLatticePairing_cast (x y : Dat.referenceLattice) :
    (Dat.referenceLatticePairing x y : ℚ) = D.harrisHodgePELForm C x y :=
  PEL.integerPairing_cast _ _ _ x y

theorem referenceLatticePairing_isAlt : Dat.referenceLatticePairing.IsAlt :=
  PEL.integerPairing_isAlt _ _ _ (D.harrisHodgePELForm_isAlt C)

theorem referenceLatticePairing_nondegenerate : Dat.referenceLatticePairing.Nondegenerate :=
  PEL.integerPairing_nondegenerate _ _ _ (Submodule.IsLattice.span_eq_top (A := ℚ))
    (D.harrisHodgePELForm_nondegenerate C)

end Reference

/-- The default reference lattice has the lattice of the datum as its `p`-adic span. -/
theorem referenceLattice_padicSpan :
    padicSpan p rationalToPadic.toLinearMap Dat.referenceLattice = Dat.lattice :=
  Dat.exists_referenceLattice.choose_spec.2.1

#print axioms exists_pairingDenominator_isPadicUnit
#print axioms span_range_rationalToPadic
#print axioms exists_referenceLattice
#print axioms referenceLattice_padicSpan
#print axioms integerOrder_le_referenceLatticeStabilizer
#print axioms referenceLattice_isInteger
#print axioms referenceLatticePairing_cast
#print axioms referenceLatticePairing_isAlt
#print axioms referenceLatticePairing_nondegenerate

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
