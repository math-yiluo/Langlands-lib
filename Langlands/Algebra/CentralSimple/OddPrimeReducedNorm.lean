import Langlands.Algebra.BrauerComparison.PeriodDegree
import Langlands.Algebra.BrauerCorestriction.BrauerClass
import Langlands.Algebra.CentralSimple.ReducedNormFiniteStage
import Langlands.Algebra.NumberFieldReducedNormLocalityProof
import Langlands.Algebra.ReducedNormSubfield
import Langlands.ClassFieldTheory.Local.DivisionEmbeddingFromSplitting
import Langlands.ClassFieldTheory.Local.LocalDivisionBrauerOrder
import Langlands.Global.FiniteCompletionLocalField
import Mathlib.FieldTheory.KummerExtension

/-! # Reduced norm surjectivity in odd prime degree -/

noncomputable section

universe u

open scoped TensorProduct
open Polynomial AdjoinRoot
open NumberField ValuativeRel Langlands.Brauer Langlands.CentralDivision
open Langlands.ClassFieldTheory.Local Langlands.LocalField

namespace Langlands.CentralSimple

section Local

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem exists_division_reducedNorm_eq (D : Type u) [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] [Algebra.IsCentral K D]
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : reducedDegree K D = p) (a : K) :
    ∃ x : D, reducedNorm K D K (1 ⊗ₜ[K] x) = a := by
  by_cases h : ∃ b : K, b ^ p = a
  · obtain ⟨b, hb⟩ := h
    refine ⟨algebraMap K D b, ?_⟩
    rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply,
      reducedNorm_scalar, hd]
    exact hb
  · let f := (X ^ p - C a : K[X])
    have hf : Irreducible f := X_pow_sub_C_irreducible_of_prime hp (fun b hb => h ⟨b, hb⟩)
    let E := AdjoinRoot f
    let : Fact (Irreducible f) := ⟨hf⟩
    let : FiniteDimensional K E := (AdjoinRoot.powerBasis hf.ne_zero).finite
    let : NontriviallyNormedField E := FiniteExtension.normedField K E
    let : ValuativeRel E := FiniteExtension.valuativeRel K E
    let : IsNonarchimedeanLocalField E := FiniteExtension.isLocalField K E
    let : ValuativeExtension K E := spectralFiniteExtension_valuativeExtension K E
    have hE : Module.finrank K E = p := by
      rw [(AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
      exact natDegree_X_pow_sub_C
    let B := divisionAlgebraCSA K D
    have hsplit : IsSplit (Langlands.Brauer.baseChange E B) := by
      apply (classOf_eq_zero_iff _).mp
      rw [← scalarExtension_classOf]
      apply (scalarExtension_eq_zero_iff_degree_nsmul K E
        (spectralFiniteExtension_algebraMap_continuous K E) _).mpr
      rw [hE, ← hd]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_classOf_dvd_reducedDegree B)
    have hdeg : Module.finrank K E = reducedDegree K D := hE.trans hd.symm
    let i := embeddingOfSplitOfReducedDegree K D E hdeg hsplit
    refine ⟨i (AdjoinRoot.root f), ?_⟩
    rw [reducedNorm_eq_field_norm K D i hdeg]
    rw [norm_root_X_pow_sub_C hp.ne_zero, ho.neg_one_pow, neg_one_mul, neg_neg]

/-- The reduced norm on units of a nonarchimedean local field is onto in odd prime degree. -/
theorem local_reducedNormUnits_surjective_of_odd_prime (A : CSA.{u, u} K)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : reducedDegree K A = p) :
    Function.Surjective (reducedNormUnits K A K) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  let : NeZero n := hn
  let : Algebra.IsCentral K D := isCentral_of_algEquiv_matrix e
  have hdim : Module.finrank K A = n * n * Module.finrank K D := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin]
  have hnD : n * reducedDegree K D = p := by
    apply Nat.mul_self_inj.mp
    calc
      _ = n * n * (reducedDegree K D * reducedDegree K D) := by ac_rfl
      _ = Module.finrank K A := by rw [← finrank_eq_reducedDegree_mul_self K D, hdim]
      _ = p * p := by rw [finrank_eq_reducedDegree_mul_self K A, hd]
  rcases hp.eq_one_or_self_of_dvd n ⟨_, hnD.symm⟩ with h | h
  · subst n
    have hdD : reducedDegree K D = p := by simpa only [one_mul] using hnD
    let eD : A ≃ₐ[K] D := e.trans (Langlands.BrauerCorestriction.matrixFinOneAlgEquiv K D)
    let B := divisionAlgebraCSA K D
    let eB : B ≃ₐ[K] A := eD.symm
    intro a
    obtain ⟨x, hx⟩ := exists_division_reducedNorm_eq K D hp ho hdD (a : K)
    let y : K ⊗[K] A := 1 ⊗ₜ[K] eB x
    have hy : reducedNorm K A K y = (a : K) :=
      (reducedNorm_one_tmul_algEquiv (A := B) (B := A) eB x).trans hx
    have hu := (isUnit_iff_reducedNorm_ne_zero A K y).mpr (hy ▸ a.ne_zero)
    exact ⟨hu.unit, Units.ext hy⟩
  · have hD : reducedDegree K D = 1 :=
      Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (hnD.trans (h.symm.trans (mul_one n).symm))
    have hD₁ : Module.finrank K D = 1 := by
      rw [finrank_eq_reducedDegree_mul_self, hD, one_mul]
    let e₀ := AlgEquiv.ofBijective (Algebra.ofId K D)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hD₁)
    apply reducedNormUnits_surjective_of_split A K
    exact ⟨n, NeZero.pos n, ⟨(Algebra.TensorProduct.lid K A).trans (e.trans e₀.symm.mapMatrix)⟩⟩

end Local

set_option backward.isDefEq.respectTransparency false in
/-- The reduced norm on units is onto in odd prime degree over a totally complex number field. -/
theorem numberField_reducedNormUnits_surjective_of_odd_prime {F : Type u} [Field F]
    [NumberField F] [IsTotallyComplex F] (A : CSA.{u, u} F)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : reducedDegree F A = p) :
    Function.Surjective (reducedNormUnits F A F) := by
  intro a
  apply numberFieldReducedNormLocality F A a
  intro v
  rcases v with w | w
  · let L := w.Completion
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    let : IsAlgClosed L := ⟨fun f => Polynomial.Splits.of_splits_map e.toRingHom
      (IsAlgClosed.splits _) (fun x _ => e.surjective x)⟩
    exact reducedNormUnits_surjective_of_split A L (isSplit_of_isAlgClosed (Langlands.Brauer.baseChange L A)) _
  · let L := Langlands.Global.FiniteCompletion F w
    let : ValuativeRel L := Langlands.Global.FiniteCompletion.valuativeRel w
    let : IsNonarchimedeanLocalField L := Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
    let B := Langlands.Brauer.baseChange L A
    have hdB : reducedDegree L B = p := (reducedDegree_baseChange F A L).trans hd
    let aL := Units.map (algebraMap F L).toMonoidHom a
    obtain ⟨z, hz⟩ := local_reducedNormUnits_surjective_of_odd_prime L B hp ho hdB aL
    let x := Units.map (Algebra.TensorProduct.lid L B).toMonoidHom z
    have hx : (1 : L) ⊗ₜ[L] (x : B) = (z : L ⊗[L] B) :=
      (Algebra.TensorProduct.lid L B).symm_apply_apply _
    refine ⟨x, Units.ext ?_⟩
    change reducedNorm F A L (x : B) = (aL : L)
    rw [← reducedNorm_baseChange A L, hx]
    exact congrArg Units.val hz

/-- The reduced norm on units is onto in odd prime degree over an algebraic extension of a
totally complex number field. -/
theorem reducedNormUnits_surjective_of_odd_prime_of_totallyComplex {F K : Type u} [Field F]
    [NumberField F] [IsTotallyComplex F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (A : CSA.{u, u} K) {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : reducedDegree K A = p) :
    Function.Surjective (reducedNormUnits K A K) := by
  apply reducedNormUnits_surjective_of_finite_stages (k := F) A
  intro E hE B hdB
  let : FiniteDimensional F E := hE
  let : NumberField E := NumberField.of_module_finite F E
  let : IsTotallyComplex E := isTotallyComplex_of_algebra F E
  exact numberField_reducedNormUnits_surjective_of_odd_prime B hp ho (hdB.trans hd)

/-- Surjectivity of reduced norm on units in odd prime degree over an algebraic extension
of a totally complex number field. -/
def OddPrimeReducedNormStatement : Prop :=
  ∀ (F K : Type u) [Field F] [NumberField F] [IsTotallyComplex F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (A : CSA.{u, u} K) (p : ℕ),
    p.Prime → Odd p → reducedDegree K A = p →
      Function.Surjective (reducedNormUnits K A K)

theorem oddPrimeReducedNorm : OddPrimeReducedNormStatement.{u} := by
  intro F K _ _ _ _ _ _ A p hp ho hd
  exact reducedNormUnits_surjective_of_odd_prime_of_totallyComplex (F := F) A hp ho hd

end Langlands.CentralSimple
