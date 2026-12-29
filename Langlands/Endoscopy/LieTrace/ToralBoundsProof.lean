import Langlands.Endoscopy.LieTrace.ToralBounds
import Langlands.Endoscopy.Nonstandard.TripleClassesProof

/-! # Proof of the reduction of nonstandard bounds to toral integrality -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
namespace ToralBoundsProof
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel Nonstandard
open scoped ValuativeRel _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie
  Weighted.RationalLie LieKernel.Instances

section Algebra
variable {F K : Type} [Field F] [ValuativeRel F] [Field K] [Algebra F K]

theorem algebraMap_integral {a : F} (ha : a ∈ 𝒪[F]) : IsIntegral 𝒪[F] (algebraMap F K a) := by
  have h : algebraMap F K a = algebraMap 𝒪[F] K ⟨a, ha⟩ :=
    (IsScalarTower.algebraMap_apply 𝒪[F] F K ⟨a, ha⟩).symm
  rw [h]
  exact isIntegral_algebraMap

/-- Integrality after scaling persists under further integral scaling. -/
theorem toralIntegral_mul {A : DiagramPinned F K} {b : F} {X : ToralPoint A.datum K}
    (h : ToralIntegral A b X) {a : F} (ha : a ∈ 𝒪[F]) : ToralIntegral A (a * b) X := by
  intro χ
  rw [map_mul, mul_assoc]
  exact (algebraMap_integral ha).mul (h χ)

/-- A common nonzero integral scaling makes finitely many algebraic elements integral. -/
theorem exists_clear (s : Finset K) (hs : ∀ x ∈ s, IsAlgebraic F x) :
    ∃ d : F, d ≠ 0 ∧ d ∈ 𝒪[F] ∧ ∀ x ∈ s, IsIntegral 𝒪[F] (algebraMap F K d * x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, one_mem _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hdO, hds⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have halg : IsAlgebraic 𝒪[F] a :=
      (IsFractionRing.isAlgebraic_iff 𝒪[F] F K).2 (hs a (Finset.mem_insert_self a s))
    obtain ⟨y, hy, hya⟩ := halg.exists_integral_multiple
    refine ⟨(y : F) * d, mul_ne_zero (by exact_mod_cast hy) hd, mul_mem y.2 hdO, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have e : algebraMap F K ((y : F) * d) * x = algebraMap F K d * (y • x) := by
        have hy' : algebraMap 𝒪[F] F y = (y : F) := rfl
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply 𝒪[F] F K y, map_mul, hy']
        ring
      rw [e]
      exact (algebraMap_integral hdO).mul hya
    · rw [map_mul, mul_assoc]
      exact (algebraMap_integral y.2).mul (hds x hx)

end Algebra

section Transport
variable {F K : Type} [Field F] [ValuativeRel F] [Field K] [Algebra F K] [IsAlgClosure F K]

/-- A linear map of geometric torus Lie algebras preserves integrality up to a fixed
nonzero scaling. -/
theorem exists_transport {A B : DiagramPinned F K}
    (L : ToralPoint A.datum K →ₗ[K] ToralPoint B.datum K) :
    ∃ d : F, d ≠ 0 ∧ ∀ c X, ToralIntegral A c X → ToralIntegral B (d * c) (L X) := by
  classical
  have : Algebra.IsAlgebraic F K := IsAlgClosure.isAlgebraic
  let bA := Module.Free.chooseBasis ℤ A.datum.X
  let bB := Module.Free.chooseBasis ℤ B.datum.X
  let e : Module.Free.ChooseBasisIndex ℤ A.datum.X → ToralPoint A.datum K :=
    fun i => (Algebra.linearMap ℤ K).comp (bA.coord i)
  have decomp : ∀ X : ToralPoint A.datum K, X = ∑ i, X (bA i) • e i := by
    intro X
    refine bA.ext fun k => ?_
    simp [e, LinearMap.sum_apply, Finsupp.single_apply]
  obtain ⟨d, hd, -, hdint⟩ := exists_clear (F := F)
    (Finset.univ.image fun p : Module.Free.ChooseBasisIndex ℤ A.datum.X ×
      Module.Free.ChooseBasisIndex ℤ B.datum.X => L (e p.1) (bB p.2))
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨d, hd, fun c X hX => ?_⟩
  have hbasis : ∀ k, algebraMap F K (d * c) * L X (bB k) ∈ integralClosure 𝒪[F] K := by
    intro k
    have hLX : L X (bB k) = ∑ i, X (bA i) * L (e i) (bB k) := by
      rw [congrArg L (decomp X), map_sum, LinearMap.sum_apply]
      simp
    rw [hLX, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    have h1 := hdint (L (e i) (bB k)) (Finset.mem_image.2 ⟨(i, k), Finset.mem_univ _, rfl⟩)
    have h2 := hX (bA i)
    have : algebraMap F K (d * c) * (X (bA i) * L (e i) (bB k)) =
        (algebraMap F K d * L (e i) (bB k)) * (algebraMap F K c * X (bA i)) := by
      rw [map_mul]; ring
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2
  intro ψ
  have hψ := bB.sum_repr ψ
  change algebraMap F K (d * c) * L X ψ ∈ integralClosure 𝒪[F] K
  rw [← hψ, map_sum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun k _ => ?_
  rw [map_zsmul, mul_smul_comm]
  exact zsmul_mem (hbasis k) _

end Transport

section Uniform
variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [Field K] [Algebra F K]

/-- On a compact set, the toral parameters of conjugates are integral after one common
scaling. -/
theorem exists_uniform {A : DiagramPinned F K} {U : F → Set A.lie} (hopen : ∀ c, IsOpen (U c))
    (hinv : ∀ c (g : rationalPoints A.group) y, g • y ∈ U c ↔ y ∈ U c)
    (hexact : ∀ c X, ToralRegular X → ∀ y ∈ stableToralClass A.pin X,
      y ∈ U c ↔ ToralIntegral A c X)
    (hcover : ∀ y, ∃ c ∈ 𝒪[F], c ≠ 0 ∧ y ∈ U c) {C : Set A.lie} (hC : IsCompact C) :
    ∃ c : F, c ≠ 0 ∧ ∀ X, ToralRegular X → ∀ y ∈ stableToralClass A.pin X,
      ∀ g : rationalPoints A.group, g • y ∈ C → ToralIntegral A c X := by
  classical
  let Idx := {c : F // c ∈ 𝒪[F] ∧ c ≠ 0}
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun i : Idx => U i.val) (fun i => hopen _)
    (fun y _ => by
      obtain ⟨c, hcO, hc, hy⟩ := hcover y
      exact Set.mem_iUnion.2 ⟨⟨c, hcO, hc⟩, hy⟩)
  refine ⟨∏ i ∈ t, (i.val : F), Finset.prod_ne_zero_iff.2 fun i _ => i.2.2, ?_⟩
  intro X hX y hy g hg
  obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.1 (ht hg)
  have hyi : ToralIntegral A i.val X := (hexact _ X hX y hy).1 ((hinv _ g y).1 hgi)
  rw [← Finset.prod_erase_mul t _ hi]
  exact toralIntegral_mul hyi (prod_mem fun j _ => j.2.1)

end Uniform

theorem nonstandardBoundsReduction : NonstandardBoundsReductionStatement := by
  intro hcut hcomp F K _ _ _ _ _ _ _ _ _ A B T
  obtain ⟨UA, hAclopen, hAinv, hAexact, hAcover⟩ := hcut A T.first.isConnectedReductive
  obtain ⟨UB, hBclopen, hBinv, hBexact, hBcover⟩ := hcut B T.second.isConnectedReductive
  obtain ⟨d, hd, hdT⟩ := exists_transport T.lieMap.toLinearMap
  obtain ⟨d', hd', hd'T⟩ := exists_transport T.lieMap.symm.toLinearMap
  have hreg := (tripleClasses T).1
  constructor
  · intro C hC
    obtain ⟨c, hc, hcC⟩ :=
      exists_uniform (fun c => (hAclopen c).isOpen) hAinv hAexact hAcover hC
    refine ⟨{r | ToralIntegral B (d * c) (T.lieMap r.X)}, UB (d * c), hBclopen _,
      ?_, ?_, ?_, ?_⟩
    · obtain ⟨Kc, hKc, hK⟩ := hcomp A T.first.isConnectedReductive (d' * (d * c))
        (mul_ne_zero hd' (mul_ne_zero hd hc))
      refine ⟨Kc, hKc, ?_⟩
      rintro x ⟨r, hr, j, rfl⟩
      refine hK _ ⟨r.X, r.regular, r.D.reps.mem j, ?_⟩
      simpa using hd'T _ _ hr
    · obtain ⟨Kc, hKc, hK⟩ := hcomp B T.second.isConnectedReductive (d * c) (mul_ne_zero hd hc)
      refine ⟨Kc, hKc, ?_⟩
      rintro x ⟨r, hr, j, rfl⟩
      exact hK _ ⟨T.lieMap r.X, (hreg r.X).1 r.regular, r.E.reps.mem j, hr⟩
    · intro r j g hg
      exact hdT _ _ (hcC r.X r.regular _ (r.D.reps.mem j) g hg)
    · intro r j g
      rw [hBinv]
      exact hBexact _ _ ((hreg r.X).1 r.regular) _ (r.E.reps.mem j)
  · intro C hC
    obtain ⟨c, hc, hcC⟩ :=
      exists_uniform (fun c => (hBclopen c).isOpen) hBinv hBexact hBcover hC
    refine ⟨{r | ToralIntegral A (d' * c) r.X}, UA (d' * c), hAclopen _, ?_, ?_, ?_, ?_⟩
    · obtain ⟨Kc, hKc, hK⟩ := hcomp B T.second.isConnectedReductive (d * (d' * c))
        (mul_ne_zero hd (mul_ne_zero hd' hc))
      refine ⟨Kc, hKc, ?_⟩
      rintro x ⟨r, hr, j, rfl⟩
      exact hK _ ⟨T.lieMap r.X, (hreg r.X).1 r.regular, r.E.reps.mem j, hdT _ _ hr⟩
    · obtain ⟨Kc, hKc, hK⟩ := hcomp A T.first.isConnectedReductive (d' * c)
        (mul_ne_zero hd' hc)
      refine ⟨Kc, hKc, ?_⟩
      rintro x ⟨r, hr, j, rfl⟩
      exact hK _ ⟨r.X, r.regular, r.D.reps.mem j, hr⟩
    · intro r j g hg
      have h := hd'T _ _ (hcC (T.lieMap r.X) ((hreg r.X).1 r.regular) _ (r.E.reps.mem j) g hg)
      simpa using h
    · intro r j g
      rw [hAinv]
      exact hAexact _ _ r.regular _ (r.D.reps.mem j)

end ToralBoundsProof

export ToralBoundsProof (nonstandardBoundsReduction)

end Langlands.Endoscopy.LieTrace
