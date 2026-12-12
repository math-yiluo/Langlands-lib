import Langlands.Representation.RealReductive.CompactEnvelopingCoinvariantCenterFiniteStatement
import Langlands.Representation.RealReductive.CompactEnvelopingNilradicalDetectionProof
import Langlands.Representation.RealReductive.SymbolInvariantIntegrality
import Langlands.Algebra.UniversalEnvelopingWordSpan

/-! # Central finiteness of compact enveloping nilradical coinvariants -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping

private theorem pbwEvaluation_one {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {r : ℕ} (b : Module.Basis (Fin r) k L) (f : L →ₗ[k] k) :
    pbwEvaluation b 0 f (1 : UniversalEnvelopingAlgebra k L) = 1 := by
  simpa [word] using pbwEvaluation_word b 0 f [] (by simp)

private theorem pbwEvaluation_generator {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {r : ℕ} (b : Module.Basis (Fin r) k L) (f : L →ₗ[k] k) (x : L) :
    pbwEvaluation b 1 f (UniversalEnvelopingAlgebra.ι k x) = f x := by
  simpa [word] using pbwEvaluation_word b 1 f [x] (by simp)

private theorem pbwEvaluation_mul {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {r : ℕ} (b : Module.Basis (Fin r) k L) (f : L →ₗ[k] k)
    {p q : ℕ} {a c : UniversalEnvelopingAlgebra k L}
    (ha : a ∈ degreeFiltration k L p) (hc : c ∈ degreeFiltration k L q) :
    pbwEvaluation b (p + q) f (a * c) = pbwEvaluation b p f a * pbwEvaluation b q f c := by
  have ha' := Langlands.Archimedean.Kostant.degreeFiltration_le_wordSpan k L p ha
  have hc' := Langlands.Archimedean.Kostant.degreeFiltration_le_wordSpan k L q hc
  clear ha hc
  induction ha' using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    induction hc' using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨m, hm, rfl⟩ := hc
      rw [show word k L l * word k L m = word k L (l ++ m) by simp [word],
        pbwEvaluation_word b (p + q) f _ (by simp; omega),
        pbwEvaluation_word b p f l hl, pbwEvaluation_word b q f m hm]
      have hlength : l.length + m.length = p + q ↔ l.length = p ∧ m.length = q := by omega
      by_cases hl' : l.length = p <;> by_cases hm' : m.length = q <;> simp [hlength, hl', hm']
    | zero => simp
    | add c₁ c₂ _ _ ih₁ ih₂ => rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]
    | smul t c _ ih => rw [mul_smul_comm, map_smul, map_smul, ih, mul_smul_comm]
  | zero => simp
  | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
  | smul t a _ ih => rw [smul_mul_assoc, map_smul, map_smul, ih, smul_mul_assoc]

private theorem pbwEvaluation_pow {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {r : ℕ} (b : Module.Basis (Fin r) k L) (f : L →ₗ[k] k)
    {a : UniversalEnvelopingAlgebra k L} (ha : a ∈ degreeFiltration k L 1) (m : ℕ) :
    a ^ m ∈ degreeFiltration k L m ∧
      pbwEvaluation b m f (a ^ m) = pbwEvaluation b 1 f a ^ m := by
  induction m with
  | zero =>
    simpa [pbwEvaluation_one] using algebraMap_mem_degreeFiltration k L 1 0
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ⟨mul_mem_degreeFiltration k L ih.1 ha, by rw [pbwEvaluation_mul b f ih.1 ha, ih.2]⟩

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

open RealReductiveGroup

local notation "L" => R.complexLieAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ

private theorem tracePowerElement_degree_evaluation {r n : ℕ}
    (b : Module.Basis (Fin r) ℂ L) {Y : Module.Basis (Fin n) ℝ R.lieAlgebra} {s : Fin n → ℝ}
    (hY : InfinitesimalBound.IsAdapted Y s) {H : R.lieAlgebra} (hH : H ∈ R.pSpace) (m : ℕ) :
    tracePowerElement Y s m ∈ degreeFiltration ℂ L m ∧
      pbwEvaluation b m (R.complexTraceCovector H) (tracePowerElement Y s m) =
        (regularTrace 𝔸 ((H : 𝔸) ^ m) : ℂ) := by
  let M := envelopingTraceMatrix (Y : Fin n → R.lieAlgebra) s
  let f := R.complexTraceCovector H
  have hM (i j : Fin (Module.finrank ℝ 𝔸)) : M i j ∈ degreeFiltration ℂ L 1 := by
    rw [show M = (generatorTraceMatrix (Y : Fin n → R.lieAlgebra) s).map
      (UniversalEnvelopingAlgebra.ι ℂ) from envelopingTraceMatrix_eq_map _ _, Matrix.map_apply,
      degreeFiltration_one]
    exact generator_mem_degreeOne ℂ L _
  have hpow (d : ℕ) (i j : Fin (Module.finrank ℝ 𝔸)) :
      (M ^ d) i j ∈ degreeFiltration ℂ L d ∧
        pbwEvaluation b d f ((M ^ d) i j) = (M.map (pbwEvaluation b 1 f) ^ d) i j := by
    induction d generalizing i j with
    | zero =>
      have hone : (1 : U L) ∈ degreeFiltration ℂ L 0 := by
        simpa using algebraMap_mem_degreeFiltration ℂ L 1 0
      simp only [pow_zero, Matrix.one_apply]
      split <;> simp only [pbwEvaluation_one, map_zero, zero_mem, hone, and_self]
    | succ d ih =>
      simp only [pow_succ, Matrix.mul_apply, map_sum, Matrix.map_apply]
      refine ⟨Submodule.sum_mem _ fun k _ => mul_mem_degreeFiltration ℂ L (ih i k).1 (hM k j), ?_⟩
      exact Finset.sum_congr rfl fun k _ => by rw [pbwEvaluation_mul b f (ih i k).1 (hM k j), (ih i k).2]
  have hf (x : L) : f x = R.complexTraceFunctional H x := by
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      change R.complexTraceCovector H (z ⊗ₜ[ℝ] X) = _
      rw [complexTraceCovector_tmul, complexTraceFunctional_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hmatrix : M.map (pbwEvaluation b 1 f) =
      ((generatorTraceMatrix (Y : Fin n → R.lieAlgebra) s).map
        (SymmetricAlgebra.ι ℂ L)).map (R.symbolEval H) := by
    ext i j
    simp only [M, envelopingTraceMatrix_eq_map, Matrix.map_apply,
      pbwEvaluation_generator, symbolEval_ι, hf]
  change (M ^ m).trace ∈ _ ∧ pbwEvaluation b m f (M ^ m).trace = _
  refine ⟨Submodule.sum_mem _ fun i _ => (hpow m i i).1, ?_⟩
  calc
    pbwEvaluation b m f (M ^ m).trace = (M.map (pbwEvaluation b 1 f) ^ m).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, map_sum, (hpow m _ _).2]
    _ = R.symbolEval H (symbolTracePower (Y : Fin n → R.lieAlgebra) s m) := by
      rw [symbolTracePower, map_trace_pow, hmatrix]
    _ = _ := symbolEval_symbolTracePower hY hH m

variable (P : ParabolicPair R)

private theorem splitPoint_mem_pSpace (H : P.splitPart) : P.splitLieInclusion H ∈ R.pSpace :=
  R.mem_pSpace.mpr (P.dagger_eq H H.property)

private theorem exists_elementaryTraceLifts {r n : ℕ} (b : Module.Basis (Fin r) ℂ L)
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : InfinitesimalBound.IsAdapted Y s)
    (μ : Fin n → Module.Dual ℝ P.splitPart)
    (htr : ∀ (H : P.splitPart) (m : ℕ), regularTrace 𝔸 ((H : 𝔸) ^ m) = ∑ j, μ j H ^ m)
    (i : ℕ) :
    ∃ z : R.envelopingCenter, z.val ∈ degreeFiltration ℂ L i ∧
      ∀ H : P.splitPart, pbwEvaluation b i (R.complexTraceCovector (P.splitLieInclusion H)) z.val =
        MvPolynomial.aeval (fun j => (μ j H : ℂ)) (MvPolynomial.esymm (Fin n) ℂ i) := by
  classical
  let power (m : ℕ) : R.envelopingCenter :=
    ⟨tracePowerElement Y s m, tracePowerElement_mem_envelopingCenter hY m⟩
  have hp (m : ℕ) (H : P.splitPart) :=
    tracePowerElement_degree_evaluation b hY (splitPoint_mem_pSpace P H) m
  have hpdeg (m : ℕ) : (power m).val ∈ degreeFiltration ℂ L m := (hp m 0).1
  have hpeval (m : ℕ) (H : P.splitPart) :
      pbwEvaluation b m (R.complexTraceCovector (P.splitLieInclusion H)) (power m).val =
        MvPolynomial.aeval (fun j => (μ j H : ℂ)) (MvPolynomial.psum (Fin n) ℂ m) := by
    rw [show (power m).val = tracePowerElement Y s m from rfl, (hp m H).2]
    change (↑(regularTrace 𝔸 ((H : 𝔸) ^ m)) : ℂ) = _
    rw [htr]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, MvPolynomial.psum, map_sum, map_pow,
      MvPolynomial.aeval_X]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine ⟨1, ?_, ?_⟩
      · simpa using algebraMap_mem_degreeFiltration ℂ L 1 0
      · intro H
        simp only [Subalgebra.coe_one, pbwEvaluation_one, MvPolynomial.esymm_zero, map_one]
    let pairs := (Finset.HasAntidiagonal.antidiagonal i).filter (fun a : ℕ × ℕ => a.1 < i)
    have hlt (a : pairs) : a.val.1 < i := (Finset.mem_filter.mp a.property).2
    have hadd (a : pairs) : a.val.1 + a.val.2 = i :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp a.property).1
    choose elem hdeg heval using fun a : pairs => ih a.val.1 (hlt a)
    let term (a : pairs) : R.envelopingCenter :=
      ((-1 : ℂ) ^ a.val.1) • (elem a * power a.val.2)
    let c : ℂ := (i : ℂ)⁻¹ * (-1 : ℂ) ^ (i + 1)
    refine ⟨c • ∑ a : pairs, term a, ?_, ?_⟩
    · change c • (Subalgebra.val R.envelopingCenter) (∑ a : pairs, term a) ∈ _
      rw [map_sum]
      apply Submodule.smul_mem
      refine Submodule.sum_mem _ fun a _ => ?_
      change ((-1 : ℂ) ^ a.val.1) • ((elem a).val * (power a.val.2).val) ∈ _
      exact Submodule.smul_mem _ _ (hadd a ▸ mul_mem_degreeFiltration ℂ L (hdeg a) (hpdeg _))
    · intro H
      let f := R.complexTraceCovector (P.splitLieInclusion H)
      let ev : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun j => (μ j H : ℂ))
      have hterm (a : pairs) :
          pbwEvaluation b i f (term a).val = (-1 : ℂ) ^ a.val.1 *
            ev (MvPolynomial.esymm (Fin n) ℂ a.val.1) *
            ev (MvPolynomial.psum (Fin n) ℂ a.val.2) := by
        change pbwEvaluation b i f (((-1 : ℂ) ^ a.val.1) • ((elem a).val * (power a.val.2).val)) = _
        have hprod := pbwEvaluation_mul b f (hdeg a) (hpdeg a.val.2)
        rw [hadd a] at hprod
        rw [map_smul, smul_eq_mul, hprod, heval a H, hpeval _ H, mul_assoc]
      have hnewton := congrArg ev (MvPolynomial.mul_esymm_eq_sum (Fin n) ℂ i)
      change ev _ = ev _ at hnewton
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnewton
      change (i : ℂ) * ev (MvPolynomial.esymm (Fin n) ℂ i) = (-1 : ℂ) ^ (i + 1) *
        ∑ a ∈ pairs, (-1 : ℂ) ^ a.1 * ev (MvPolynomial.esymm (Fin n) ℂ a.1) *
          ev (MvPolynomial.psum (Fin n) ℂ a.2) at hnewton
      rw [← Finset.sum_attach, Finset.attach_eq_univ] at hnewton
      change pbwEvaluation b i f (c • Subalgebra.val R.envelopingCenter (∑ a : pairs, term a)) = ev _
      simp only [map_smul, map_sum, Subalgebra.coe_val, hterm, smul_eq_mul, c, mul_assoc (i : ℂ)⁻¹]
      rw [← hnewton, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hi.ne'), one_mul]

private theorem esymm_root {n : ℕ} (x : Fin n → ℂ) (j : Fin n) :
    (-x j) ^ n + ∑ i : Fin n, MvPolynomial.aeval x
      (MvPolynomial.esymm (Fin n) ℂ (n - (i : ℕ))) * (-x j) ^ (i : ℕ) = 0 := by
  classical
  let p : Polynomial ℂ := ∏ k, (Polynomial.X + Polynomial.C (x k))
  have hm : p.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_add_C _
  have hd : p.natDegree = n := by
    dsimp only [p]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_add_C _]
    simp
  have he : p.eval (-x j) = 0 := by
    change Polynomial.evalRingHom (-x j) (∏ k, (Polynomial.X + Polynomial.C (x k))) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hc (i : Fin n) : p.coeff i = MvPolynomial.aeval x
      (MvPolynomial.esymm (Fin n) ℂ (n - (i : ℕ))) := by
    dsimp only [p]
    rw [Finset.prod_X_add_C_coeff _ _ (by simp [i.isLt.le]), MvPolynomial.esymm, map_sum]
    simp
  rw [hm.as_sum, hd, Polynomial.eval_add, Polynomial.eval_X_pow, Polynomial.eval_finsetSum,
    Finset.sum_range] at he
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow, hc] using he

local notation "A" => P.iwasawaSplit
local notation "Q" => P.complexSplitNilradical

private def splitBaseChangeEquiv : (ℂ ⊗[ℝ] P.splitPart) ≃ₗ[ℂ] A :=
  let realEquiv : P.splitPart ≃ₗ[ℝ] P.splitLieSubalgebra :=
    { toFun := fun x => ⟨P.splitLieInclusion x, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let complexEquiv : P.complexSplitAlgebra ≃ₗ[ℂ] A :=
    { toFun := fun x => ⟨⟨x.val, P.complexSplitAlgebra_le_complexSplitNilradical x.property⟩,
        x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (realEquiv.baseChange ℝ ℂ _ _).trans
    ((Submodule.toBaseChange.toLinearEquiv ℂ P.splitLieSubalgebra.toSubmodule).trans complexEquiv)

private def splitGenerator (x : P.splitPart) : A :=
  splitBaseChangeEquiv P ((1 : ℂ) ⊗ₜ[ℝ] x)

private theorem splitGenerator_val (x : P.splitPart) :
    (splitGenerator P x).val.val = (1 : ℂ) ⊗ₜ[ℝ] P.splitLieInclusion x :=
  rfl

private def splitCovector (H : P.splitPart) : A →ₗ[ℂ] ℂ :=
  ((R.complexTraceCovector (P.splitLieInclusion H)).comp
    P.complexSplitNilradical.incl.toLinearMap).comp P.iwasawaSplit.incl.toLinearMap

private def splitTraceForm : LinearMap.BilinForm ℝ P.splitPart :=
  (involutionTraceForm R.dagger).restrict P.splitPart

private theorem splitTraceForm_nondegenerate : (splitTraceForm P).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx => ?_
  by_contra hne
  have hpos := involutionTraceForm_self_pos R.dagger_isPositive (x := (x : 𝔸))
    fun h0 => hne (Subtype.ext h0)
  exact hpos.ne' (hx x)

private theorem splitTraceForm_comm (x y : P.splitPart) :
    splitTraceForm P x y = splitTraceForm P y x :=
  involutionTraceForm_comm R.dagger x y

private theorem splitCovector_splitGenerator (H x : P.splitPart) :
    splitCovector P H (splitGenerator P x) = (splitTraceForm P H x : ℂ) := by
  change R.complexTraceCovector (P.splitLieInclusion H) (splitGenerator P x).val.val = _
  rw [splitGenerator_val, complexTraceCovector_tmul, one_mul]
  rfl

private theorem exists_splitBasis_traceCovectors :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) ℂ A), ∀ t : Fin r → ℝ,
      ∃ H : P.splitPart, splitCovector P H = b.constr ℂ (fun i => (t i : ℂ)) := by
  let r := Module.finrank ℝ P.splitPart
  let a : Module.Basis (Fin r) ℝ P.splitPart := Module.finBasis ℝ P.splitPart
  let b := (a.baseChange ℂ).map (splitBaseChangeEquiv P)
  let e := (splitTraceForm P).toDual (splitTraceForm_nondegenerate P)
  refine ⟨r, b, fun t => ?_⟩
  let H := e.symm (a.constr ℝ t)
  refine ⟨H, b.ext fun i => ?_⟩
  have hb : b i = splitGenerator P (a i) := by
    simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply, splitGenerator]
  rw [Module.Basis.constr_basis, hb, splitCovector_splitGenerator]
  have h := DFunLike.congr_fun (e.apply_symm_apply (a.constr ℝ t)) (a i)
  rw [Module.Basis.constr_basis] at h
  exact congrArg ((↑) : ℝ → ℂ) h

private theorem exists_splitTraceGenerators {n : ℕ}
    (μ : Fin n → Module.Dual ℝ P.splitPart)
    (hfaith : ∀ H : P.splitPart, (∀ j, μ j H = 0) → H = 0) :
    ∃ a : Fin n → A, Submodule.span ℂ (Set.range a) = ⊤ ∧
      ∀ (j : Fin n) (H : P.splitPart), splitCovector P H (a j) = -(μ j H : ℂ) := by
  let e := (splitTraceForm P).toDual (splitTraceForm_nondegenerate P)
  let realGen (j : Fin n) := e.symm (-μ j)
  have he (j : Fin n) (H : P.splitPart) : splitTraceForm P H (realGen j) = -μ j H :=
    (splitTraceForm_comm P H (realGen j)).trans (DFunLike.congr_fun (e.apply_symm_apply _) H)
  have hspan : Submodule.span ℝ (Set.range realGen) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let H := e.symm f
    have hH : H = 0 := hfaith H fun j => by
      apply neg_eq_zero.mp
      rw [← he j H]
      exact (DFunLike.congr_fun (e.apply_symm_apply f) (realGen j)).trans
        (hker (Submodule.subset_span (Set.mem_range_self j)))
    apply hf
    rw [← e.apply_symm_apply f, ← show H = e.symm f from rfl, hH, map_zero]
  refine ⟨fun j => splitGenerator P (realGen j), ?_, fun j H => ?_⟩
  · let f := TensorProduct.mk ℝ ℂ P.splitPart 1
    calc
      Submodule.span ℂ (Set.range fun j => splitGenerator P (realGen j)) =
          (Submodule.span ℂ (f '' Set.range realGen)).map (splitBaseChangeEquiv P).toLinearMap := by
        rw [Submodule.map_span, Set.image_image, ← Set.range_comp']
        rfl
      _ = ⊤ := by
        rw [← Submodule.baseChange_span, hspan, Submodule.baseChange_top, Submodule.map_top,
          LinearEquiv.range]
  · rw [splitCovector_splitGenerator, he, Complex.ofReal_neg]

private theorem exists_splitWordTail {n : ℕ} (l : List (Fin n)) (hl : n * n < l.length) :
    ∃ (j : Fin n) (tail : List (Fin n)), l.Perm (List.replicate n j ++ tail) := by
  have hcount : ∃ j, n ≤ l.count j := by
    by_contra! h
    have hsum : ∑ j ∈ l.toFinset, l.count j ≤ ∑ j ∈ l.toFinset, n :=
      Finset.sum_le_sum fun j _ => (h j).le
    rw [List.sum_toFinset_count_eq_length, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : l.toFinset.card ≤ n := by simpa using Finset.card_le_univ l.toFinset
    exact (not_lt_of_ge (hsum.trans (Nat.mul_le_mul_right n hcard))) hl
  obtain ⟨j, hj⟩ := hcount
  have hs : List.Subperm (List.replicate n j) l := by
    apply List.subperm_iff_count.mpr
    intro k
    by_cases hk : j = k
    · simpa [← hk] using hj
    · simp [List.count_replicate, hk]
  obtain ⟨l', hp, hs⟩ := List.subperm_iff.mp hs
  obtain ⟨tail, ht⟩ := hs.exists_perm_append
  exact ⟨j, tail, hp.symm.trans ht⟩

open CompactEnvelopingInduction
open Langlands.Archimedean.HarishChandraPair

private def splitEnvelopingInclusion : U A →ₐ[ℂ] U L :=
  (LieEnvelopingEquiv.map P.complexSplitNilradical.incl).comp
    (LieEnvelopingEquiv.map P.iwasawaSplit.incl)

private theorem splitEnvelopingInclusion_generator (x : A) :
    splitEnvelopingInclusion P (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ x.val.val := by
  simp only [splitEnvelopingInclusion, AlgHom.comp_apply, LieEnvelopingEquiv.map_generator]
  rfl

private theorem splitEnvelopingInclusion_word (l : List A) :
    splitEnvelopingInclusion P (word ℂ A l) = word ℂ L (l.map (fun x => x.val.val)) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [word_cons, map_mul, splitEnvelopingInclusion_generator, ih, List.map_cons]

variable (hP : P.IsMinimal) (E : ModuleRep.{v, u, w} R.compactPair)

private def ambientCoinvariantTensor (e : E.Space) :
    U L →ₗ[ℂ] NilradicalCoinvariants P E :=
  (nilradicalImage P E).mkQ.comp
    ((InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)).mkQ.comp
      ((TensorProduct.mk ℂ (U L) E.Space).flip e))

private def splitCoinvariantTensor (e : E.Space) : U A →ₗ[ℂ] NilradicalCoinvariants P E :=
  (ambientCoinvariantTensor P E e).comp (splitEnvelopingInclusion P).toLinearMap

private theorem nilradicalCoordinates_splitCoinvariantTensor (e : E.Space) (a : U A) :
    nilradicalCoordinates P hP E (splitCoinvariantTensor P E e a) = a ⊗ₜ[ℂ] e := by
  change nilradicalCoordinates P hP E
    ((nilradicalImage P E).mkQ (tensor E (splitEnvelopingInclusion P a) e)) = _
  rw [nilradicalCoordinates_mkQ]
  exact nilradicalProjection_tensor_split P hP E a e

private theorem coinvariantCenterAction_ambientTensor (hR : R.IsInnerType)
    (z : R.envelopingCenter) (a : U L) (e : E.Space) :
    coinvariantCenterAction P E hR z (ambientCoinvariantTensor P E e a) =
      ambientCoinvariantTensor P E e (z.val * a) := by
  change coinvariantCenterAction P E hR z ((nilradicalImage P E).mkQ (tensor E a e)) =
    (nilradicalImage P E).mkQ (tensor E (z.val * a) e)
  rw [coinvariantCenterAction_mkQ, envelopingAction_tensor]

private theorem splitWord_centerRelation (hR : R.IsInnerType)
    {r s n : ℕ} (bL : Module.Basis (Fin r) ℂ L) (bA : Module.Basis (Fin s) ℂ A)
    (hb : ∀ t : Fin s → ℝ, ∃ H, splitCovector P H = bA.constr ℂ (fun i => (t i : ℂ)))
    (μ : Fin n → Module.Dual ℝ P.splitPart) (j : Fin n) (a : A)
    (ha : ∀ H, splitCovector P H a = -(μ j H : ℂ))
    (z : ℕ → R.envelopingCenter) (hzd : ∀ i, (z i).val ∈ degreeFiltration ℂ L i)
    (hze : ∀ i (H : P.splitPart),
      pbwEvaluation bL i (R.complexTraceCovector (P.splitLieInclusion H)) (z i).val =
        MvPolynomial.aeval (fun j => (μ j H : ℂ)) (MvPolynomial.esymm (Fin n) ℂ i))
    (tail : List A) (e : E.Space) :
    letI := coinvariantCenterModule P E hR
    let c (i : ℕ) := (UniversalEnvelopingAlgebra.ι ℂ a) ^ i * word ℂ A tail
    nilradicalCoordinates P hP E (splitCoinvariantTensor P E e (c n) +
      ∑ i : Fin n, z (n - (i : ℕ)) • splitCoinvariantTensor P E e (c i)) ∈
        tensorDegreeFiltration ℂ A E.Space (n + tail.length - 1) := by
  classical
  let := coinvariantCenterModule P E hR
  intro c
  let ambient := splitEnvelopingInclusion P
  let x := UniversalEnvelopingAlgebra.ι ℂ a.val.val
  let y := ambient (word ℂ A tail)
  let d := n + tail.length
  let D := ambient (c n) + ∑ i : Fin n, (z (n - (i : ℕ))).val * ambient (c i)
  have hrewrite (i : ℕ) : ambient (c i) = x ^ i * y := by
    change splitEnvelopingInclusion P ((UniversalEnvelopingAlgebra.ι ℂ a) ^ i * word ℂ A tail) = _
    rw [map_mul, map_pow, splitEnvelopingInclusion_generator]
  have hx : x ∈ degreeFiltration ℂ L 1 := by
    rw [degreeFiltration_one]
    exact generator_mem_degreeOne ℂ L _
  have hy : y ∈ degreeFiltration ℂ L tail.length := by
    change splitEnvelopingInclusion P (word ℂ A tail) ∈ _
    rw [splitEnvelopingInclusion_word]
    simpa only [List.length_map] using word_mem_degreeFiltration ℂ L (tail.map (fun a => a.val.val))
  have hD (H : P.splitPart) :
      D ∈ degreeFiltration ℂ L d ∧
        pbwEvaluation bL d (R.complexTraceCovector (P.splitLieInclusion H)) D = 0 := by
    let f := R.complexTraceCovector (P.splitLieInclusion H)
    let ev : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun j => (μ j H : ℂ))
    let β := -(μ j H : ℂ)
    let η := pbwEvaluation bL tail.length f y
    have hxc : pbwEvaluation bL 1 f x = β := (pbwEvaluation_generator bL f _).trans (ha H)
    have hc (i : ℕ) : ambient (c i) ∈ degreeFiltration ℂ L (i + tail.length) ∧
        pbwEvaluation bL (i + tail.length) f (ambient (c i)) = β ^ i * η := by
      rw [hrewrite]
      obtain ⟨hp, he⟩ := pbwEvaluation_pow bL f hx i
      exact ⟨mul_mem_degreeFiltration ℂ L hp hy, by rw [pbwEvaluation_mul bL f hp hy, he, hxc]⟩
    have hdeg (i : Fin n) : n - (i : ℕ) + (i + tail.length) = d := by
      dsimp [d]
      have := i.isLt
      omega
    refine ⟨Submodule.add_mem _ (hc n).1 (Submodule.sum_mem _ fun i _ =>
      hdeg i ▸ mul_mem_degreeFiltration ℂ L (hzd _) (hc i).1), ?_⟩
    have ht (i : Fin n) :
        pbwEvaluation bL d f ((z (n - (i : ℕ))).val * ambient (c i)) =
          (ev (MvPolynomial.esymm (Fin n) ℂ (n - (i : ℕ))) * β ^ (i : ℕ)) * η := by
      have h := pbwEvaluation_mul bL f (hzd (n - (i : ℕ))) (hc i).1
      rw [hdeg i, hze _ H, (hc i).2, ← mul_assoc] at h
      exact h
    change pbwEvaluation bL (n + tail.length) f D = _
    rw [show D = ambient (c n) + ∑ i : Fin n, (z (n - (i : ℕ))).val * ambient (c i) from rfl,
      map_add, (hc n).2, map_sum]
    change β ^ n * η + ∑ i : Fin n, pbwEvaluation bL d f ((z (n - (i : ℕ))).val * ambient (c i)) = _
    simp only [ht, ← Finset.sum_mul, ← add_mul, show β ^ n + ∑ i : Fin n,
      ev (MvPolynomial.esymm (Fin n) ℂ (n - (i : ℕ))) * β ^ (i : ℕ) = 0 from
      esymm_root (fun j => (μ j H : ℂ)) j, zero_mul]
  let q := nilradicalProjection P hP E (tensor E D e)
  have hq (H : P.splitPart) : q ∈ tensorDegreeFiltration ℂ A E.Space d ∧
      pbwTensorEvaluation bA d (splitCovector P H) q = 0 := by
    have := nilradicalProjection_tensor_degree_evaluation P hP E bL bA
      (R.complexTraceCovector (P.splitLieInclusion H))
      (R.complexTraceCovector_kAlgebra (splitPoint_mem_pSpace P H))
      (fun x => P.complexTraceCovector_nilradical H ⟨x.val.val, x.property⟩) (hD H).1 e
    exact ⟨this.1, by simpa only [q, splitCovector, (hD H).2, zero_smul] using this.2⟩
  have hpred : d - 1 + 1 = d := by
    dsimp [d]
    have := j.isLt
    omega
  have hq' : q ∈ tensorDegreeFiltration ℂ A E.Space (d - 1) := by
    apply mem_tensorDegreeFiltration_of_evaluation bA
    · rw [hpred]
      exact (hq 0).1
    · intro t
      obtain ⟨H, hH⟩ := hb t
      rw [hpred, ← hH]
      exact (hq H).2
  have hrel : splitCoinvariantTensor P E e (c n) +
      ∑ i : Fin n, z (n - (i : ℕ)) • splitCoinvariantTensor P E e (c i) =
        ambientCoinvariantTensor P E e D := by
    change ambientCoinvariantTensor P E e (ambient (c n)) +
      ∑ i : Fin n, coinvariantCenterAction P E hR (z (n - (i : ℕ)))
        (ambientCoinvariantTensor P E e (ambient (c i))) = _
    simp only [D, map_add, map_sum, coinvariantCenterAction_ambientTensor]
  rw [hrel]
  change nilradicalCoordinates P hP E ((nilradicalImage P E).mkQ (tensor E D e)) ∈ _
  rw [nilradicalCoordinates_mkQ]
  exact hq'

set_option maxHeartbeats 800000 in
/-- The nilradical coinvariants of compact enveloping induction from a finite
coefficient space are finitely generated over the enveloping centre. -/
theorem compactEnvelopingCoinvariantCenterFinite :
    CompactEnvelopingCoinvariantCenterFiniteStatement.{u, v, w} := by
  classical
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR P hP E _
  let := coinvariantCenterModule P E hR
  let := coinvariantCenter_isScalarTower P E hR
  let bL := Module.finBasis ℂ R.complexLieAlgebra
  obtain ⟨r, bA, hbA⟩ := exists_splitBasis_traceCovectors P
  obtain ⟨n, μ, hfaith, htr⟩ := exists_mulLeft_eigenvalues P.splitPart P.dagger_eq P.commute
  obtain ⟨a, hspan, ha⟩ := exists_splitTraceGenerators P μ hfaith
  obtain ⟨_, Y, s, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  choose z hzd hze using exists_elementaryTraceLifts P bL hY μ htr
  let Split := P.iwasawaSplit
  let B := n * n
  let bE := Module.finBasis ℂ E.Space
  let Index := Σ d : Fin (B + 1), (Fin d → Fin n) × Fin (Module.finrank ℂ E.Space)
  let v (i : Index) : NilradicalCoinvariants P E := splitCoinvariantTensor P E
    (bE i.2.2) (word ℂ Split ((List.ofFn i.2.1).map a))
  let S := Submodule.span R.envelopingCenter (Set.range v)
  let q := nilradicalCoordinates P hP E
  let T := (S.restrictScalars ℂ).comap q.symm.toLinearMap
  have hshort (l : List (Fin n)) (hl : l.length ≤ B) (e : E.Space) :
      splitCoinvariantTensor P E e (word ℂ Split (l.map a)) ∈ S := by
    let c := splitEnvelopingInclusion P (word ℂ Split (l.map a))
    let J : E.Space →ₗ[ℂ] NilradicalCoinvariants P E :=
      (nilradicalImage P E).mkQ.comp
        ((InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)).mkQ.comp
          (TensorProduct.mk ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) E.Space c))
    change J e ∈ S
    rw [← bE.sum_repr e, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    apply (S.restrictScalars ℂ).smul_mem
    apply Submodule.subset_span
    refine ⟨⟨⟨l.length, by omega⟩, l.get, i⟩, ?_⟩
    change splitCoinvariantTensor P E (bE i) (word ℂ Split ((List.ofFn l.get).map a)) = J (bE i)
    rw [List.ofFn_get]
    rfl
  have hall (d : ℕ) : tensorDegreeFiltration ℂ Split E.Space d ≤ T := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, e, hu, rfl⟩
      let K := T.comap ((TensorProduct.mk ℂ (UniversalEnvelopingAlgebra ℂ Split) E.Space).flip e)
      change u ∈ K
      rw [← span_boundedWords_eq_degreeFiltration ℂ Split _ hspan] at hu
      apply (Submodule.span_le.mpr ?_) hu
      intro _ hw
      obtain ⟨w, hw, hwd, rfl⟩ := hw
      choose idx hidx using fun i : Fin w.length => hw (w.get i) (List.get_mem w i)
      let l := List.ofFn idx
      have hw' : l.map a = w := by
        rw [show l = List.ofFn idx from rfl, List.map_ofFn]
        exact (congrArg List.ofFn (funext hidx)).trans (List.ofFn_get w)
      have hl : l.length ≤ d := by simpa only [← hw', List.length_map] using hwd
      rw [← hw']
      change q.symm (word ℂ Split (l.map a) ⊗ₜ[ℂ] e) ∈ S
      rw [← nilradicalCoordinates_splitCoinvariantTensor P hP E, LinearEquiv.symm_apply_apply]
      by_cases hsd : l.length ≤ B
      · exact hshort l hsd e
      obtain ⟨j, tail, hp⟩ := exists_splitWordTail l (lt_of_not_ge hsd)
      have hlen : n + tail.length = l.length := by simpa using hp.length_eq.symm
      let c (i : ℕ) := (UniversalEnvelopingAlgebra.ι ℂ (a j)) ^ i * word ℂ Split (tail.map a)
      have hlower (m : ℕ) (hm : m < d) {b : UniversalEnvelopingAlgebra ℂ Split}
          (hdeg : b ∈ degreeFiltration ℂ Split m) : splitCoinvariantTensor P E e b ∈ S := by
        have h := ih m hm (tmul_mem_tensorDegreeFiltration hdeg e)
        change q.symm (b ⊗ₜ[ℂ] e) ∈ S at h
        rwa [← nilradicalCoordinates_splitCoinvariantTensor P hP E, LinearEquiv.symm_apply_apply] at h
      have hcenter (i : Fin n) : splitCoinvariantTensor P E e (c i) ∈ S := by
        have hgen : UniversalEnvelopingAlgebra.ι ℂ (a j) ∈ degreeFiltration ℂ Split 1 := by
          rw [degreeFiltration_one]
          exact generator_mem_degreeOne ℂ Split _
        have htail : word ℂ Split (tail.map a) ∈ degreeFiltration ℂ Split tail.length := by
          simpa only [List.length_map] using word_mem_degreeFiltration ℂ Split (tail.map a)
        have hlt : (i : ℕ) + tail.length < d := by
          have := i.isLt
          omega
        exact hlower _ hlt (mul_mem_degreeFiltration ℂ Split (pbwEvaluation_pow bA 0 hgen i).1 htail)
      have hrel := splitWord_centerRelation P hP E hR bL bA hbA μ j (a j) (ha j)
        z hzd hze (tail.map a) e
      have hn : l.length - 1 < d := by
        have := j.isLt
        omega
      have h := ih (l.length - 1) hn (by simpa only [List.length_map, hlen] using hrel)
      change q.symm (q (splitCoinvariantTensor P E e (c n) +
        ∑ i : Fin n, z (n - (i : ℕ)) • splitCoinvariantTensor P E e (c i))) ∈ S at h
      rw [LinearEquiv.symm_apply_apply] at h
      have hsum : ∑ i : Fin n, z (n - (i : ℕ)) • splitCoinvariantTensor P E e (c i) ∈ S :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hcenter i)
      have hc : splitCoinvariantTensor P E e (c n) ∈ S := (S.add_mem_iff_left hsum).mp h
      have hdiff := word_sub_word_mem_of_perm ℂ Split (hp.map a)
      have hwc : word ℂ Split ((List.replicate n j ++ tail).map a) = c n := by
        simp [word, c, Split]
      rw [List.length_map, hwc] at hdiff
      have h := hlower _ hn hdiff
      rw [map_sub] at h
      exact (S.sub_mem_iff_left hc).mp h
  have htop : S = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨d, hd⟩ := exists_mem_tensorDegreeFiltration (q x)
    have h := hall d hd
    change q.symm (q x) ∈ S at h
    rwa [LinearEquiv.symm_apply_apply] at h
  have hfg : S.FG := Submodule.fg_span (Set.finite_range v)
  rw [htop] at hfg
  exact ⟨hfg⟩

end Langlands.RealReductive
