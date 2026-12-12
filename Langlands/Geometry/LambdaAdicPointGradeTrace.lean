import Langlands.Geometry.LambdaAdicComparison
import WeilConjectures.TraceFormula.BaseChange.Supertrace
import WeilConjectures.WeilSheaf.PointTraceComparison

/-! # Categorical trace in terms of the scalar-extended graded pieces -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Shimura.Coefficients LambdaAdicRealization
open scoped BigOperators CategoryTheory.Obj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] boundedConstructibleBraiding

noncomputable local instance (priority := 30000) pointGradeDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

/-- The categorical trace of an endomorphism at a separably closed point is
the alternating trace of its cohomological graded pieces on their support. -/
def PointGradeTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    (Q : Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧) [HasRightDual Q] (v : Q ⟶ Q) (N : ℕ),
    (∀ i : ℤ, FiniteDimensional (PadicAlgCl ℓ) ((pointGrade ℓ Ω i).obj Q)) →
    (∀ i : ℤ, i < 0 ∨ (N : ℤ) ≤ i → IsZero ((pointGrade ℓ Ω i).obj Q)) →
    categoricalTrace v = padicAlgClUnitEndRingHom ℓ (point Ω)
      (∑ i ∈ Finset.range N, (-1 : PadicAlgCl ℓ) ^ i *
        LinearMap.trace (PadicAlgCl ℓ) _ ((pointGrade ℓ Ω i).map v).hom)

set_option maxHeartbeats 1300000 in
theorem pointGradeTrace : PointGradeTraceStatement.{u} := by
  intro ℓ _ Ω _ _ _ _ Q _ v N hfinite hzero
  let I := (boundedConstructible
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (point Ω).left)).ι
  let D := (nonempty_shiftDecomposition_point ℓ Ω Q).some.map I
  let _ := DerivedCategory.braidedCategory' (PointMod ℓ Ω)
  let _ : HasRightDual (I.obj Q) :=
    @HasRightDual.mk _ _ _ _ (I.obj (Qᘁ)) (ExactPairing.map I Q (Qᘁ))
  let negNat : ℕ ↪ ℤ := ⟨fun i ↦ -(i : ℤ), by intro a b h; exact_mod_cast neg_injective h⟩
  let degrees := (Finset.range N).map negNat
  have hvan (n : ℤ) (hn : n ∉ degrees) :
      IsZero ((gradedHom ℓ Ω n).obj (I.obj Q)) := by
    have hn' : -n < 0 ∨ (N : ℤ) ≤ -n := by
      by_contra! h
      apply hn
      refine Finset.mem_map.mpr ⟨(-n).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change -(((-n).toNat : ℕ) : ℤ) = n
      rw [Int.toNat_of_nonneg h.1, neg_neg]
    have hh := hzero (-n) hn'
    change IsZero ((gradedHom ℓ Ω (- -n)).obj (I.obj Q)) at hh
    rwa [neg_neg] at hh
  have hdeg (j : D.ι) : D.deg j ∈ degrees := by
    by_contra hj
    let n := D.deg j
    have h := ModuleCat.isZero_iff_subsingleton.mp (hvan n hj)
    have hIncl : D.incl j = 0 := h.elim (gradedHomMk ℓ Ω (D.incl j)) 0
    have hUnit : IsZero (shiftedUnit ℓ Ω n) := (IsZero.iff_id_eq_zero _).2 (calc
      _ = D.incl j ≫ D.proj j := (D.incl_proj_self j).symm
      _ = 0 := by rw [hIncl, zero_comp])
    exact zero_ne_one ((shiftedUnitEquiv ℓ Ω n).injective
      (hUnit.eq_of_src (gradedHomHom ℓ Ω (shiftedUnitEquiv ℓ Ω n 0))
        (gradedHomHom ℓ Ω (shiftedUnitEquiv ℓ Ω n 1))))
  have (n : ℤ) : FiniteDimensional (PadicAlgCl ℓ) ((gradedHom ℓ Ω n).obj (I.obj Q)) := by
    have hh := hfinite (-n)
    change FiniteDimensional (PadicAlgCl ℓ) ((gradedHom ℓ Ω (- -n)).obj (I.obj Q)) at hh
    rwa [neg_neg] at hh
  have htrace : trace (I.map v) = I.map (trace v) := by
    have h := I.trace_eq_unitEndRingHom_trace v (I.map v) (Iso.refl _) (by simp)
    change trace (I.map v) = 𝟙 _ ≫ I.map (trace v) ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h
  apply End.ext
  apply I.map_injective
  change I.map (trace v) = _
  rw [← htrace, trace_eq_pointScalar_sum ℓ Ω D degrees hdeg]
  change (pointScalar ℓ Ω _).asHom = (pointScalar ℓ Ω _).asHom
  congr 2
  rw [show degrees = (Finset.range N).map negNat from rfl, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((-(i : ℤ)).negOnePow : ℤ) • _ = (-1 : PadicAlgCl ℓ) ^ i * _
  rw [Int.negOnePow_neg, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rfl

section ScalarExtension

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]

/-- Extension along the coefficient embedding carries the λ-adic trace to the
linear trace of the scalar-extended operator. -/
theorem trace_extendedLambdaModules (A : CoefficientPresentation ℓ 𝒪 K)
    {V : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪} [FiniteDimensional K (lambdaSpace K V)] (v : V ⟶ V) :
    LinearMap.trace (PadicAlgCl ℓ) _ ((extendedLambdaModules A).map v).hom =
      A.embedding (lambdaTrace K v) := by
  let _ := A.embedding.toAlgebra
  let f := (CategoryTheory.Limits.limMap v).hom.baseChange K
  let e : (PadicAlgCl ℓ ⊗[K] lambdaSpace K V) ≃ₗ[PadicAlgCl ℓ]
      (extendedLambdaModules A).obj V := ULift.moduleEquiv.symm
  change LinearMap.trace (PadicAlgCl ℓ) _ (e.conj (f.baseChange (PadicAlgCl ℓ))) = _
  rw [LinearMap.trace_conj']
  have : Module.Free K (lambdaSpace K V) := Module.Free.of_divisionRing K (lambdaSpace K V)
  exact LinearMap.trace_baseChange f (PadicAlgCl ℓ)

/-- Degreewise intertwining is preserved by taking the trace and summing over
the finite cohomological range. -/
theorem categoricalTrace_eq_lambdaTrace_range (A : CoefficientPresentation ℓ 𝒪 K)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Fact (ringChar Ω).Prime]
    [Fact (ringChar Ω ≠ ℓ)]
    {Q : Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧} [HasRightDual Q]
    (v : Q ⟶ Q) (N : ℕ) {V : ℕ → (ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪)}
    (t : ∀ i, V i ⟶ V i)
    (e : ∀ i : ℕ, (extendedLambdaModules A).obj (V i) ≅ (pointGrade ℓ Ω i).obj Q)
    (hcomp : ∀ i : ℕ, (extendedLambdaModules A).map (t i) ≫ (e i).hom =
      (e i).hom ≫ (pointGrade ℓ Ω i).map v)
    (hfinite : ∀ i : ℕ, FiniteDimensional K (lambdaSpace K (V i)))
    (hnegative : ∀ i : ℤ, i < 0 → IsZero ((pointGrade ℓ Ω i).obj Q))
    (heventual : ∀ i : ℕ, N ≤ i → Subsingleton (lambdaSpace K (V i))) :
    categoricalTrace v = padicAlgClUnitEndRingHom ℓ (point Ω)
      (A.embedding (∑ i ∈ Finset.range N, (-1 : K) ^ i * lambdaTrace K (t i))) := by
  let _ := A.embedding.toAlgebra
  have hfiniteGrade (i : ℤ) : FiniteDimensional (PadicAlgCl ℓ) ((pointGrade ℓ Ω i).obj Q) := by
    by_cases hi : i < 0
    · have := ModuleCat.isZero_iff_subsingleton.mp (hnegative i hi)
      have : Finite ((pointGrade ℓ Ω i).obj Q) := Finite.of_subsingleton
      infer_instance
    · rw [← Int.toNat_of_nonneg (le_of_not_gt hi)]
      have := hfinite i.toNat
      have : FiniteDimensional (PadicAlgCl ℓ) ((extendedLambdaModules A).obj (V i.toNat)) :=
        inferInstanceAs (Module.Finite (PadicAlgCl ℓ)
          (ULift.{u + 1} (PadicAlgCl ℓ ⊗[K] lambdaSpace K (V i.toNat))))
      exact Module.Finite.equiv (e i.toNat).toLinearEquiv
  have hzeroGrade (i : ℤ) (hi : i < 0 ∨ (N : ℤ) ≤ i) :
      IsZero ((pointGrade ℓ Ω i).obj Q) := by
    rcases hi with hi | hi
    · exact hnegative i hi
    · have hcast := Int.toNat_of_nonneg (show 0 ≤ i by omega)
      have := heventual i.toNat (by omega)
      have : Subsingleton ((extendedLambdaModules A).obj (V i.toNat)) :=
        inferInstanceAs (Subsingleton (ULift.{u + 1} (PadicAlgCl ℓ ⊗[K] lambdaSpace K (V i.toNat))))
      rw [← hcast]
      exact (ModuleCat.isZero_of_subsingleton _).of_iso (e i.toNat).symm
  rw [pointGradeTrace ℓ Ω Q v N hfiniteGrade hzeroGrade]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hfinite i
  rw [map_mul, map_pow, map_neg, map_one, ← trace_extendedLambdaModules A (t i)]
  congr 1
  exact LinearMap.trace_eq_of_linearEquiv_comp_eq (e i).toLinearEquiv
    (congrArg ModuleCat.Hom.hom (hcomp i))

end ScalarExtension

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
