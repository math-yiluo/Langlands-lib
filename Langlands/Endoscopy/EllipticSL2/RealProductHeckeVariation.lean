import Langlands.Endoscopy.EllipticSL2.RealProductHeckeScalar
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.Topology.Separation.Connected

/-! # Variation of the complementary Hecke product with finite factors fixed -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (ψ : HeckeCharacter K) (T : Finset (FinitePlace K)) {d : K}

/-- The Hilbert image, finite Hecke factors and norm moduli on `T` stay fixed. -/
def heckeFibre (x : (Extension d)ˣ) : Set (Extension d)ˣ :=
  {y | hilbertMap d y = hilbertMap d x ∧ ∀ v ∈ T,
    heckeFinite ψ y v = heckeFinite ψ x v ∧ finiteModulus y v = finiteModulus x v}

theorem mem_heckeFibre (x : (Extension d)ˣ) : x ∈ heckeFibre ψ T x :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private def absUnit (F : Type) [NormedField F] : Fˣ →* ℂˣ :=
  Units.map (Complex.ofRealHom.toMonoidHom.comp (normHom : F →*₀ ℝ).toMonoidHom)

private def window (v : FinitePlace K) : Set (FiniteCompletion K v) :=
  Units.val '' {a : (FiniteCompletion K v)ˣ |
    ψ.finiteComponent v a = 1 ∧ absUnit _ a = 1}

private theorem window_nhds (v : FinitePlace K) : window ψ v ∈ 𝓝 1 := by
  let F := FiniteCompletion K v
  let : LocallyCompactSpace F :=
    (isCompact_adicCompletionIntegers K v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers K).zero_mem)
  have : LocallyCompactSpace Fˣ := IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace
  have : TotallyDisconnectedSpace Fˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩
  have ha : Continuous (absUnit F) :=
    (Complex.continuous_ofReal.comp continuous_norm).units_map _
  have ho := (Langlands.isOpen_ker_of_continuous_complex_character
    (ψ.finiteComponent v).toMonoidHom (ψ.finiteComponent v).continuous).inter
      (Langlands.isOpen_ker_of_continuous_complex_character (absUnit F) ha)
  exact (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ ho).mem_nhds
    ⟨1, ⟨map_one (ψ.finiteComponent v), map_one (absUnit F)⟩, rfl⟩

private theorem mul_mem (x : (Extension d)ˣ) (a : Kˣ)
    (ha : ∀ v : T, finiteScalars T a v ∈ window ψ v.val) :
    x * scalarUnits d a ∈ heckeFibre ψ T x := by
  refine ⟨by rw [map_mul, hilbertMap_scalarUnits, mul_one], fun v hv => ?_⟩
  let f := algebraMap K (FiniteCompletion K v)
  obtain ⟨u, ⟨hu, hn⟩, he⟩ := ha ⟨v, hv⟩
  have eu : Units.map f.toMonoidHom a = u := Units.ext he.symm
  have heq : normUnit (f d) (extendUnit f d (scalarUnits d a)) = u ^ 2 := by
    rw [extendUnit_scalar, eu]
    apply Units.ext
    change Algebra.norm _ (scalarUnits (f d) u).val = _
    rw [scalarUnits_val, Algebra.norm_algebraMap, QuadraticAlgebra.finrank_eq_two,
      Units.val_pow_eq_pow_val]
  have h₁ : heckeFinite ψ (scalarUnits d a) v = 1 := by
    change ψ.finiteComponent v (normUnit (f d) (extendUnit f d _)) = 1
    rw [heq, map_pow, hu, one_pow]
  have h₂ : finiteModulus (scalarUnits d a) v = 1 := by
    change absUnit _ (normUnit (f d) (extendUnit f d _)) = 1
    rw [heq, map_pow, hn, one_pow]
  constructor
  · rw [show heckeFinite ψ (x * scalarUnits d a) v =
        heckeFinite ψ x v * heckeFinite ψ (scalarUnits d a) v by
          simp only [heckeFinite, map_mul], h₁, mul_one]
  · rw [show finiteModulus (x * scalarUnits d a) v =
        finiteModulus x v * finiteModulus (scalarUnits d a) v by
          simp only [finiteModulus, map_mul], h₂, mul_one]

variable (r : I ↪ RealPlace K) [Fintype I] [Nonempty I]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]

omit [Nonempty I] [∀ i, Fact (¬ IsSquare (radicands r d i))] in
/-- The quadratic norm of a real scalar forgets its sign. -/
theorem heckeScalarProduct_abs (d : K) (t : I → ℝˣ) :
    heckeScalarProduct r ψ d (fun i => Units.mk0 |(t i).val| (abs_ne_zero.mpr (t i).ne_zero)) =
      heckeScalarProduct r ψ d t := by
  apply Finset.prod_congr rfl
  intro i _
  unfold heckeReal
  simp only [MonoidHom.comp_apply]
  apply congrArg
  apply congrArg
  apply Units.ext
  change Algebra.norm ℝ (scalarUnits _ _).val = Algebra.norm ℝ (scalarUnits _ _).val
  rw [scalarUnits_val, scalarUnits_val, Algebra.norm_algebraMap, Algebra.norm_algebraMap,
    QuadraticAlgebra.finrank_eq_two, Units.val_mk0, sq_abs]

omit [Nonempty I] in
theorem heckeScalarProduct_preconnected :
    IsPreconnected (Set.range (heckeScalarProduct r ψ d)) := by
  let E (t : I → ℝ) (i : I) := Units.mk0 (Real.exp (t i)) (Real.exp_pos _).ne'
  have hc : Continuous E := continuous_pi fun i =>
    Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      (Real.continuous_exp.comp (continuous_apply i))
  have he : Set.range (heckeScalarProduct r ψ d) = Set.range (heckeScalarProduct r ψ d ∘ E) := by
    refine Set.Subset.antisymm ?_ (Set.range_comp_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    refine ⟨fun i => Real.log |(t i).val|, ?_⟩
    refine Eq.trans (congrArg (heckeScalarProduct r ψ d) ?_) (heckeScalarProduct_abs ψ r d t)
    exact funext fun i => Units.ext (Real.exp_log (abs_pos.mpr (t i).ne_zero))
  rw [he]
  exact isPreconnected_range ((continuous_heckeScalarProduct r ψ).comp hc)

/-- Even with all specified local factors frozen, finitely many complementary
values are possible only when the selected norm pullbacks are all trivial. -/
theorem heckeComplement_finite_iff (x : (Extension d)ˣ) :
    (heckeComplement ψ r '' heckeFibre ψ T x).Finite ↔ ∀ i, heckeReal ψ r d i = 1 := by
  constructor
  · intro hf
    let W : Set (Scalars T) := {s | ∀ v, s v ∈ window ψ v.val}
    have hW : W ∈ 𝓝 (1 : Scalars T) :=
      Filter.eventually_all.mpr fun v =>
        (continuous_apply v).continuousAt.preimage_mem_nhds (window_nhds ψ v.val)
    let D := heckeComplement ψ r '' heckeFibre ψ T x
    let C := (fun z => heckeComplement ψ r x / z) '' D
    have hC : C.Finite := hf.image _
    have hsub : Set.range (heckeScalarProduct r ψ d) ⊆ C := by
      rintro _ ⟨t, rfl⟩
      refine (dense_realScalars r hW).induction_on (p := fun u => heckeScalarProduct r ψ d u ∈ C)
        t (hC.isClosed.preimage (continuous_heckeScalarProduct r ψ)) fun a => ?_
      refine ⟨_, ⟨_, mul_mem ψ T x a.val a.property, rfl⟩, ?_⟩
      rw [heckeComplement_mul, heckeComplement_scalar, ← div_eq_mul_inv]
      exact div_div_cancel _ _
    have hs : (Set.range (heckeScalarProduct r ψ d)).Subsingleton := by
      by_contra hn
      exact (heckeScalarProduct_preconnected ψ r).infinite_of_nontrivial
        (Set.not_subsingleton_iff.mp hn) (hC.subset hsub)
    apply (heckeComplement_scalar_iff r ψ).mp
    intro a
    rw [heckeComplement_scalar, inv_eq_one]
    exact hs (Set.mem_range_self _) ⟨1, by simp [heckeScalarProduct]⟩
  · intro h
    apply (Set.finite_singleton (1 : ℂˣ)).subset
    rintro _ ⟨y, _, rfl⟩
    exact heckeComplement_trivial r ψ h y

theorem exists_heckeFibre_avoid (x : (Extension d)ˣ) (h : ¬ ∀ i, heckeReal ψ r d i = 1)
    {B : Set ℂˣ} (hB : B.Finite) :
    ∃ y ∈ heckeFibre ψ T x, heckeComplement ψ r y ∉ B := by
  by_contra! he
  apply h
  apply (heckeComplement_finite_iff ψ T r x).mp
  apply hB.subset
  rintro _ ⟨y, hy, rfl⟩
  exact he y hy

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
