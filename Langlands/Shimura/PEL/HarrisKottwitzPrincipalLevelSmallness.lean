import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalPrincipalReduction

/-! # Principal tame levels are sufficiently small -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace Langlands.Shimura.SmallLevels

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Langlands.Global
open scoped NumberField

section RightOrder

variable {A : Type*} [Ring A] [Algebra ℚ A] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ A) (v : FinitePlace ℚ)

local notation "Kv" => FiniteCompletion ℚ v
local notation "bv" => b.baseChange (FiniteCompletion ℚ v)

/-- The right order of the `v`-adic lattice spanned by a basis `b` of `A`: the elements `z` of
`ℚ_v ⊗ A` such that every `(1 ⊗ bᵢ) z` has integral coordinates in the basis `1 ⊗ b`. -/
def latticeRightOrder : NonUnitalSubring (FiniteCompletion ℚ v ⊗[ℚ] A) where
  carrier := {z | ∀ i j, (bv).repr ((bv) i * z) j ∈ v.adicCompletionIntegers ℚ}
  add_mem' {z z'} hz hz' i j := by
    rw [mul_add, map_add, Finsupp.add_apply]
    exact (v.adicCompletionIntegers ℚ).toSubring.add_mem (hz i j) (hz' i j)
  zero_mem' i j := by
    rw [mul_zero, map_zero, Finsupp.zero_apply]
    exact (v.adicCompletionIntegers ℚ).toSubring.zero_mem
  neg_mem' {z} hz i j := by
    rw [mul_neg, map_neg, Finsupp.neg_apply]
    exact (v.adicCompletionIntegers ℚ).toSubring.neg_mem (hz i j)
  mul_mem' {z z'} hz hz' i j := by
    have e : (bv) i * (z * z') = ∑ k, (bv).repr ((bv) i * z) k • ((bv) k * z') := by
      conv_lhs => rw [← mul_assoc, ← (bv).sum_repr ((bv) i * z)]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => smul_mul_assoc _ _ _
    rw [e, map_sum, Finsupp.finsetSum_apply]
    refine (v.adicCompletionIntegers ℚ).toSubring.sum_mem fun k _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (v.adicCompletionIntegers ℚ).toSubring.mul_mem (hz i k) (hz' k j)

theorem mem_latticeRightOrder {z : FiniteCompletion ℚ v ⊗[ℚ] A} :
    z ∈ latticeRightOrder b v ↔
      ∀ i j, (bv).repr ((bv) i * z) j ∈ v.adicCompletionIntegers ℚ :=
  Iff.rfl

variable {b v}

/-- `⋂ₖ q^k Λ' = 0` for the right order `Λ'` of a `v`-adic lattice and a prime `q` contained in
`v`. -/
theorem eq_zero_of_forall_mem_powMul_latticeRightOrder {q : ℕ} (hv : (q : 𝓞 ℚ) ∈ v.asIdeal)
    (x : FiniteCompletion ℚ v ⊗[ℚ] A) (hx : ∀ k, x ∈ powMul (latticeRightOrder b v) q k) :
    x = 0 := by
  have hcoord (i j : ι) : (bv).repr ((bv) i * x) j = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_pow_lt₀ (valued_natCast_lt_one hv)
      (Units.mk0 _ ((Valued.v).ne_zero_iff.2 hne))
    obtain ⟨y, hy, hxy⟩ := mem_powMul.1 (hx n)
    have hentry : (bv).repr ((bv) i * x) j = (q : Kv) ^ n * (bv).repr ((bv) i * y) j := by
      have e : (q : FiniteCompletion ℚ v ⊗[ℚ] A) ^ n * y = ((q : Kv) ^ n) • y := by
        rw [Algebra.smul_def, map_pow, map_natCast]
      rw [← hxy, e, mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hy' : Valued.v ((bv).repr ((bv) i * y) j) ≤ 1 := hy i j
    have hle : Valued.v ((bv).repr ((bv) i * x) j) ≤ Valued.v (q : Kv) ^ n := by
      rw [hentry, map_mul, map_pow]
      exact mul_le_of_le_one_right' hy'
    exact lt_irrefl _ (hle.trans_lt hn)
  have hzero (i : ι) : (bv) i * x = 0 :=
    (bv).repr.injective (by ext j; rw [hcoord i j, map_zero, Finsupp.zero_apply])
  calc x = (∑ i, (bv).repr 1 i • (bv) i) * x := by rw [(bv).sum_repr, one_mul]
    _ = ∑ i, (bv).repr 1 i • ((bv) i * x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hzero i, smul_zero]

end RightOrder

end Langlands.Shimura.SmallLevels

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField Langlands.Global Langlands.Shimura.SmallLevels
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_tmul
  changeCoefficients_scalar)
open HarrisKottwitzPrimeLocalTuple (TameGroup TameLevel TameLevelSufficientlySmall)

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
    [Dat.ReferenceLattice]

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "Λ" => Dat.awayReferenceLattice
local notation "bQ" => (Module.finBasis ℤ Dat.referenceLattice).extendOfIsLattice ℚ

/-- The component at a place `w` not above `p` of an element of the away reference lattice has
integral coordinates in the basis extending an integer basis of the reference lattice. -/
theorem repr_changeCoefficients_mem_of_mem_awayReferenceLattice (w : PrimeToFinitePlace p)
    {y : V} (hy : y ∈ Λ) (k : Fin (Module.finrank ℤ Dat.referenceLattice)) :
    ((bQ).baseChange (FiniteCompletion ℚ w.1)).repr
        (changeCoefficients (A := A) (DefiniteForms.primeToEvaluation p w) y) k ∈
      w.1.adicCompletionIntegers ℚ := by
  let := referenceAwayScalarModule (A := A) (p := p)
  let bw := (bQ).baseChange (FiniteCompletion ℚ w.1)
  let ev := changeCoefficients (A := A) (DefiniteForms.primeToEvaluation p w)
  rw [Dat.awayReferenceLattice_eq_span_basis] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have e : ev (Dat.referenceAwayBasis i) = bw i := by
      simp only [ev, bw, referenceAwayBasis, Module.Basis.baseChange_apply,
        changeCoefficients_tmul, map_one]
    rw [e, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact (w.1.adicCompletionIntegers ℚ).toSubring.one_mem
    · exact (w.1.adicCompletionIntegers ℚ).toSubring.zero_mem
  | zero =>
    rw [map_zero, map_zero, Finsupp.zero_apply]
    exact (w.1.adicCompletionIntegers ℚ).toSubring.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact (w.1.adicCompletionIntegers ℚ).toSubring.add_mem hx hy
  | smul r x _ hx =>
    have e : ev (r • x) = (DefiniteForms.primeToEvaluation p w (r : R)) • ev x := by
      have h : r • x = algebraMap R V (r : R) * x := Algebra.smul_def (r : R) x
      rw [h, map_mul, changeCoefficients_scalar, Algebra.smul_def]
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (w.1.adicCompletionIntegers ℚ).toSubring.mul_mem (r.property w) hx

/-- **Principal tame levels are sufficiently small.** Let `q ≥ 3` be a prime, `w` the place of
`ℚ` above `q` (not above `p`), and `m` a multiple of `q`. A tame level whose subgroup is the
principal congruence subgroup modulo `m` of the reference lattice satisfies the smallness
condition at `w`: its only elements whose component at `w` has finite order have trivial
component at `w`. -/
theorem tameLevelSufficientlySmall_of_awayPrincipalCongruence {q : ℕ} (hq : q.Prime)
    (hq3 : 3 ≤ q) (w : PrimeToFinitePlace p) (hw : (q : 𝓞 ℚ) ∈ w.1.asIdeal) {m : ℕ}
    (hqm : q ∣ m) {U : TameLevel D p} (hU : U.subgroup = Dat.awayPrincipalCongruence m) :
    TameLevelSufficientlySmall D p U := by
  let := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let : IsSimpleRing A := D.simple
  let σ := D.rationalInvolution
  let Kw := FiniteCompletion ℚ w.1
  let bw := (bQ).baseChange Kw
  let ev := changeCoefficients (A := A) (DefiniteForms.primeToEvaluation p w)
  refine ⟨w, fun g hg hfin => ?_⟩
  rw [hU] at hg
  set x := DefiniteForms.primeToLocalMap σ p w (MulOpposite.unop g) with hx
  set X : Kw ⊗[ℚ] A := ((x.1.1 : (Kw ⊗[ℚ] A)ˣ) : Kw ⊗[ℚ] A) with hX
  have hXu : X = ev ((g.unop.val.1 : Vˣ) : V) := rfl
  obtain ⟨t, rfl⟩ := hqm
  -- the component at `w` is `1` modulo `q` times the right order of the `w`-adic lattice
  have hmem : X - 1 ∈ powMul (latticeRightOrder bQ w.1) q 1 := by
    refine mem_powMul.2 ⟨((q : Kw)⁻¹) • (X - 1), fun i k => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := ((Dat.mem_awayPrincipalCongruence (q * t) g).mp hg).2
        (Dat.referenceAwayBasis i) (by
          rw [Dat.awayReferenceLattice_eq_span_basis]
          exact Submodule.subset_span (Set.mem_range_self i))
      have hbi : ev (Dat.referenceAwayBasis i) = bw i := by
        simp only [ev, bw, referenceAwayBasis, Module.Basis.baseChange_apply,
          changeCoefficients_tmul, map_one]
      have hq0 : (q : Kw) ≠ 0 := by
        rw [← map_natCast (algebraMap ℚ Kw)]
        exact (map_ne_zero_iff _ (algebraMap ℚ Kw).injective).2 (Nat.cast_ne_zero.2 hq.ne_zero)
      have e : bw i * ((q : Kw)⁻¹ • (X - 1)) = t • ev (y : V) := by
        have h1 := congrArg ev hy
        rw [map_nsmul, map_sub, map_mul, hbi, ← hXu] at h1
        rw [mul_smul_comm, mul_sub, mul_one, ← h1, mul_smul, ← Nat.cast_smul_eq_nsmul Kw q,
          smul_smul, inv_mul_cancel₀ hq0, one_smul]
      rw [e, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
      exact (w.1.adicCompletionIntegers ℚ).toSubring.mul_mem
        (natCast_mem (w.1.adicCompletionIntegers ℚ).toSubring t)
        (Dat.repr_changeCoefficients_mem_of_mem_awayReferenceLattice w y.property k)
    · have hq0 : (q : Kw) ≠ 0 := by
        rw [← map_natCast (algebraMap ℚ Kw)]
        exact (map_ne_zero_iff _ (algebraMap ℚ Kw).injective).2 (Nat.cast_ne_zero.2 hq.ne_zero)
      rw [pow_one, mul_smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul Kw q, smul_smul,
        inv_mul_cancel₀ hq0, one_smul]
  let f : σ.Points Kw →* Kw ⊗[ℚ] A :=
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (σ.baseChange Kw).similitudes.subtype)
  have h1 : X = 1 :=
    eq_one_of_isOfFinOrder (natCast_mul_eq_zero hq.ne_zero)
      (eq_zero_of_forall_mem_powMul_latticeRightOrder hw) hq hq3 hmem (f.isOfFinOrder hfin)
  have : Nontrivial (Kw ⊗[ℚ] A) :=
    (Algebra.TensorProduct.includeRight_injective (A := Kw) (B := A)
      (algebraMap ℚ Kw).injective).nontrivial
  have hmemS := ((σ.baseChange Kw).mem_similitudes_iff x.1).1 x.2
  rw [← hX, h1, AlgebraInvolution.apply_one, one_mul] at hmemS
  have hc : ((x.1.2 : Kwˣ) : Kw) = 1 :=
    (algebraMap Kw (Kw ⊗[ℚ] A)).injective (by rw [← hmemS, map_one])
  exact Subtype.ext (Prod.ext (Units.ext h1) (Units.ext hc))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
