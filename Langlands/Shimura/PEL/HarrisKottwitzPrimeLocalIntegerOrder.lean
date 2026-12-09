import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDatum
import Langlands.Shimura.PEL.IntegralOrder

/-! # An integer order recovering the prime-local order -/

noncomputable section

open NumberField
open Langlands.PrimeLocalIntegers

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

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

private abbrev denominators (p : ℕ) [Fact p.Prime] : Submonoid ℤ :=
  (Ideal.span {(p : ℤ)}).primeCompl

private def orderBasisLattice : Submodule ℤ A :=
  Submodule.span ℤ (insert 1 (Set.range fun i => (Dat.basis i : A)))

private theorem one_mem_orderBasisLattice : (1 : A) ∈ Dat.orderBasisLattice :=
  Submodule.subset_span (Set.mem_insert 1 _)

private theorem orderBasisLattice_fg : Dat.orderBasisLattice.FG :=
  Submodule.fg_span ((Set.finite_range fun i => (Dat.basis i : A)).insert 1)

private theorem orderBasisLattice_le :
    Dat.orderBasisLattice ≤ Dat.order.toSubmodule.restrictScalars ℤ := by
  apply Submodule.span_le.mpr
  rintro x (rfl | ⟨i, rfl⟩)
  · exact Dat.order.one_mem
  · exact (Dat.basis i).prop

private theorem exists_int_multiple_mem_orderBasisLattice (x : Dat.order) :
    ∃ d : denominators p, (d : ℤ) • (x : A) ∈ Dat.orderBasisLattice := by
  let c (i : Fin Dat.rank) := Dat.basis.repr x i
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (denominators p) c
  choose z hz using hd
  have hrep : (d : ℤ) • x = ∑ i, z i • Dat.basis i := by
    rw [← Int.cast_smul_eq_zsmul (PrimeLocalIntegers p), ← Dat.basis.sum_repr x, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((d : ℤ) : PrimeLocalIntegers p) • (c i • Dat.basis i) = _
    have hzi := hz i
    rw [Algebra.smul_def] at hzi
    simp only [eq_intCast] at hzi
    rw [smul_smul, ← hzi]
    exact Int.cast_smul_eq_zsmul (PrimeLocalIntegers p) (z i) (Dat.basis i)
  refine ⟨d, ?_⟩
  have he := congrArg (fun y : Dat.order => (y : A)) hrep
  rw [AddSubmonoidClass.coe_finsetSum] at he
  rw [show (d : ℤ) • (x : A) = ∑ i, z i • (Dat.basis i : A) from he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))))

private theorem exists_common_int_multiple_mem_orderBasisLattice
    (s : Finset A) (f : A → A) (hf : ∀ a ∈ s, f a ∈ Dat.order) :
    ∃ d : denominators p, ∀ a ∈ s, (d : ℤ) • f a ∈ Dat.orderBasisLattice := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨d, hd⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    obtain ⟨e, he⟩ := Dat.exists_int_multiple_mem_orderBasisLattice
      ⟨f a, hf a (Finset.mem_insert_self _ _)⟩
    refine ⟨d * e, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [Submonoid.coe_mul, mul_smul]
      exact Dat.orderBasisLattice.smul_mem (d : ℤ) he
    · rw [Submonoid.coe_mul, mul_comm, mul_smul]
      exact Dat.orderBasisLattice.smul_mem (e : ℤ) (hd x hx)

private theorem exists_int_multiple_mem_orderBasisStabilizer (a : A) (ha : a ∈ Dat.order) :
    ∃ d : denominators p, (d : ℤ) • a ∈ PEL.latticeStabilizer Dat.orderBasisLattice := by
  obtain ⟨s, hs⟩ := Dat.orderBasisLattice_fg
  obtain ⟨d, hd⟩ := Dat.exists_common_int_multiple_mem_orderBasisLattice s (a * ·)
    (fun x hx => Dat.order.mul_mem ha (Dat.orderBasisLattice_le
      (hs ▸ Submodule.subset_span hx)))
  refine ⟨d, ?_⟩
  intro x hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => simpa only [smul_mul_assoc] using hd x hx
  | zero => simp
  | add x y _ _ hx hy => simpa only [mul_add] using Dat.orderBasisLattice.add_mem hx hy
  | smul m x _ hx => simpa only [mul_smul_comm] using Dat.orderBasisLattice.smul_mem m hx

/-- The involution-stable part of the stabilizer of the integer span of `1` and the order basis. -/
def integerOrder : Subalgebra ℤ A :=
  PEL.involutionStableCore
    (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
    (PEL.latticeStabilizer Dat.orderBasisLattice)

theorem integerOrder_le {a : A} (ha : a ∈ Dat.integerOrder) : a ∈ Dat.order := by
  exact Dat.orderBasisLattice_le (by simpa using ha.1 1 Dat.one_mem_orderBasisLattice)

/-- The integer order includes into the prime-local order. -/
def integerOrderInclusion : Dat.integerOrder →+* Dat.order where
  toFun a := ⟨a, Dat.integerOrder_le a.prop⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem integerOrderInclusion_injective : Function.Injective Dat.integerOrderInclusion :=
  fun _ _ h => Subtype.ext (congrArg (fun x : Dat.order => (x : A)) h)

/-- Restriction of the positive involution to the integer order. -/
def integerOrderInvolution : AlgebraInvolution ℤ Dat.integerOrder :=
  let σ := (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
  { linear :=
      { toFun := fun a => ⟨σ a, (PEL.involution_mem_involutionStableCore σ _ a).mpr a.prop⟩
        map_add' := fun a b => Subtype.ext (σ.apply_add a b)
        map_smul' := fun m a => Subtype.ext (σ.linear.map_smul_of_tower m (a : A)) }
    map_one := Subtype.ext σ.apply_one
    map_mul a b := Subtype.ext (σ.apply_mul a b)
    involutive a := Subtype.ext (σ.apply_apply a) }

/-- The two restrictions of the involution agree under the inclusion. -/
theorem integerOrderInclusion_involution (a : Dat.integerOrder) :
    Dat.integerOrderInclusion (Dat.integerOrderInvolution a) =
      Dat.orderInvolution (Dat.integerOrderInclusion a) := rfl

/-- The inclusion admits a denominator prime to `p` for every element of the local order. -/
theorem exists_int_multiple_mem_integerOrder (a : A) (ha : a ∈ Dat.order) :
    ∃ d : (Ideal.span {(p : ℤ)}).primeCompl, (d : ℤ) • a ∈ Dat.integerOrder := by
  let σ := (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
  obtain ⟨d, hd⟩ := Dat.exists_int_multiple_mem_orderBasisStabilizer a ha
  obtain ⟨e, he⟩ := Dat.exists_int_multiple_mem_orderBasisStabilizer (σ a)
    (Dat.involution_mem a ha)
  refine ⟨d * e, ?_, ?_⟩
  · rw [Submonoid.coe_mul, mul_comm, mul_smul]
    exact (PEL.latticeStabilizer Dat.orderBasisLattice).smul_mem hd (e : ℤ)
  · change σ ((↑(d * e) : ℤ) • a) ∈ _
    rw [show σ ((↑(d * e) : ℤ) • a) = (↑(d * e) : ℤ) • σ a from
      σ.linear.map_smul_of_tower _ _, Submonoid.coe_mul, mul_smul]
    exact (PEL.latticeStabilizer Dat.orderBasisLattice).smul_mem he (d : ℤ)

instance integerOrder_finite : Module.Finite ℤ Dat.integerOrder := by
  have := PEL.latticeStabilizer_finite Dat.orderBasisLattice Dat.orderBasisLattice_fg
    Dat.one_mem_orderBasisLattice
  exact PEL.involutionStableCore_finite _ _

instance integerOrder_isLattice : Submodule.IsLattice ℚ Dat.integerOrder.toSubmodule where
  fg := Module.Finite.iff_fg.mp Dat.integerOrder_finite
  span_eq_top := by
    apply PEL.span_eq_top_of_int_multiples
    intro a
    obtain ⟨m, hm, ha⟩ := PEL.exists_int_multiple_mem
      (Dat.order.toSubmodule.restrictScalars ℤ) (x := a)
      (by change a ∈ Submodule.span ℚ (Dat.order : Set A); rw [Dat.span_order]; trivial)
    obtain ⟨d, hd⟩ := Dat.exists_int_multiple_mem_integerOrder (m • a) ha
    have hd0 : (d : ℤ) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp
        (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)}) d.prop)
    exact ⟨(d : ℤ) * m, mul_ne_zero hd0 hm, by rw [mul_smul]; exact hd⟩

instance integerOrder_free : Module.Free ℤ Dat.integerOrder :=
  Submodule.IsLattice.free ℚ Dat.integerOrder.toSubmodule

/-- A finite integer basis of the order. -/
def integerOrderBasis :
    Module.Basis (Fin (Module.finrank ℤ Dat.integerOrder)) ℤ Dat.integerOrder :=
  Module.finBasis ℤ Dat.integerOrder

/-- A chosen integer basis multiple for computing the prime-local determinant. -/
def integerOrderBasisLift (i : Fin Dat.rank) : Dat.integerOrder :=
  ⟨_, (Dat.exists_int_multiple_mem_integerOrder (Dat.basis i : A) (Dat.basis i).prop).choose_spec⟩

/-- The corresponding multiples are by units of the prime-local integers. -/
def integerOrderBasisUnit (i : Fin Dat.rank) : (PrimeLocalIntegers p)ˣ :=
  (IsLocalization.map_units (PrimeLocalIntegers p)
    (Dat.exists_int_multiple_mem_integerOrder (Dat.basis i : A) (Dat.basis i).prop).choose).unit

theorem integerOrderInclusion_basisLift (i : Fin Dat.rank) :
    Dat.integerOrderInclusion (Dat.integerOrderBasisLift i) =
      (Dat.integerOrderBasisUnit i : PrimeLocalIntegers p) • Dat.basis i := by
  unfold integerOrderBasisUnit
  rw [IsUnit.unit_spec]
  apply Subtype.ext
  change ((Dat.exists_int_multiple_mem_integerOrder (Dat.basis i : A)
      (Dat.basis i).prop).choose : ℤ) • (Dat.basis i : A) = _
  rw [SetLike.val_smul, eq_intCast, Int.cast_smul_eq_zsmul]

#print axioms one_mem_orderBasisLattice
#print axioms orderBasisLattice_fg
#print axioms orderBasisLattice_le
#print axioms exists_int_multiple_mem_orderBasisLattice
#print axioms exists_common_int_multiple_mem_orderBasisLattice
#print axioms exists_int_multiple_mem_orderBasisStabilizer
#print axioms integerOrder_le
#print axioms integerOrderInclusion_injective
#print axioms integerOrderInclusion_involution
#print axioms exists_int_multiple_mem_integerOrder
#print axioms integerOrderInclusion_basisLift

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
