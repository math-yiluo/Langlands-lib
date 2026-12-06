import Langlands.Covering.GenuineEnvelopingRightTranslation
import Langlands.Covering.KazhdanPatterson.KPEisensteinInfinitesimalEvaluation
import Langlands.Covering.KazhdanPatterson.KPEisensteinArchimedeanSmoothness
import Langlands.Automorphic.GeneralLinearHilbertCenterFinite
import Langlands.Representation.Archimedean.JacquetFunctionalCenter

/-! # Center-finiteness of Kazhdan–Patterson inducing sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Archimedean.JacquetCenter
open NumberField
open NormalizedTwoCocycle.Extension (projection)
open ArchimedeanGL (EnvelopingAlgebra EnvelopingCenter ComplexLieAlgebra RealLieAlgebra
  centerInclusion complexify realLieAlgebraToMatrix envelopingGenerator)
open scoped Classical TensorProduct Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]

local notation "V" => ArchimedeanMatrix K r
local notation "L" => ComplexLieAlgebra K r
local notation "Z" => EnvelopingCenter K r

private def weightDiagonal (i : Fin r) : mixedEmbedding.mixedSpace K :=
  algebraMap ℝ (mixedEmbedding.mixedSpace K) (-(i.val : ℝ))

private def weightLieElement : L := complexify K r
  ((realLieAlgebraToMatrix K r).symm (Matrix.diagonal weightDiagonal))

private def loweringElements (K : Type u) [Field K] (r : ℕ) : Set (ComplexLieAlgebra K r) :=
  {y | ∃ (i j : Fin r) (z : ℂ) (x : mixedEmbedding.mixedSpace K), j < i ∧
    y = z ⊗ₜ[ℝ] (realLieAlgebraToMatrix K r).symm (Matrix.single i j x)}

omit [NumberField K] in
private theorem weightDiagonal_commutator_single (i j : Fin r) (x : mixedEmbedding.mixedSpace K)
    (hji : j < i) :
    Matrix.diagonal weightDiagonal * Matrix.single i j x -
      Matrix.single i j x * Matrix.diagonal weightDiagonal =
        (-((i.val - j.val : ℕ) : ℝ)) • (Matrix.single i j x : V) := by
  have hw : weightDiagonal (K := K) i - weightDiagonal (K := K) j =
      algebraMap ℝ (mixedEmbedding.mixedSpace K) (-((i.val - j.val : ℕ) : ℝ)) := by
    rw [weightDiagonal, weightDiagonal, ← map_sub, Nat.cast_sub hji.le]
    congr 1
    ring
  apply Matrix.ext
  intro k l
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  by_cases hk : i = k
  · by_cases hl : j = l
    · subst k
      subst l
      rw [Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩, mul_comm x, ← sub_mul, hw, Algebra.smul_def]
    · simp [Matrix.single, hl]
  · simp [Matrix.single, hk]

omit [NumberField K] in
private theorem weightLieElement_bracket_lowering (y : L) (hy : y ∈ loweringElements K r) :
    ∃ k : ℕ, 0 < k ∧ ⁅weightLieElement (K := K) (r := r), y⁆ = -((k : ℂ) • y) := by
  obtain ⟨i, j, z, x, hji, rfl⟩ := hy
  refine ⟨i.val - j.val, Nat.sub_pos_of_lt hji, ?_⟩
  have he : ⁅(realLieAlgebraToMatrix K r).symm (Matrix.diagonal weightDiagonal),
      (realLieAlgebraToMatrix K r).symm (Matrix.single i j x)⁆ =
      (-((i.val - j.val : ℕ) : ℝ)) • (realLieAlgebraToMatrix K r).symm (Matrix.single i j x) := by
    apply (realLieAlgebraToMatrix K r).injective
    simp only [ArchimedeanGL.realLieAlgebraToMatrix_lie, map_smul, LinearEquiv.apply_symm_apply]
    exact weightDiagonal_commutator_single i j x hji
  rw [weightLieElement, ArchimedeanGL.complexify_apply, LieAlgebra.ExtendScalars.bracket_tmul,
    one_mul, he, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ]
  simp only [Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_natCast, neg_smul]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (χ : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ χ
local notation "p" => kpNumberFieldAdelicProjection D

private theorem inducingSection_smooth (f : S) :
    letI := D.adelicTopology
    IsArchimedeanSmooth p f.val := by
  let := D.adelicTopology
  exact ((mem_borelInducedFunctions p (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    _ _ χ f.val).mp (Submodule.mem_inf.mp f.property).1).2.1

private def inducingSectionEnvelopingAction : EnvelopingAlgebra K r →ₐ[ℂ] Module.End ℂ S := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let hp := kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
  let sm := inducingSection_smooth D σ c hOpen hπ hA hσ χ
  let ρ (X : EnvelopingAlgebra K r) : Module.End ℂ S :=
    { toFun := fun f => ⟨envelopingDerivative p X f.val,
        kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ X f.property⟩
      map_add' f g := Subtype.ext (envelopingDerivative_add hp X (sm f) (sm g))
      map_smul' a f := Subtype.ext (envelopingDerivative_smul hp X a (sm f)) }
  have hone (f : S) : envelopingDerivative p 1 f.val = f.val := by
    funext e
    obtain ⟨h, hh⟩ := sm f e
    rw [envelopingDerivative_eq_of_slice hp 1 hh, ArchimedeanGL.envelopingAction_one]
    have heq := (mem_of_mem_nhds hh) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
    simpa only [mul_one] using heq.symm
  exact
    { toFun := ρ
      map_one' := LinearMap.ext fun f => Subtype.ext (hone f)
      map_mul' X Y := LinearMap.ext fun f => Subtype.ext (envelopingDerivative_mul hp (sm f) X Y)
      map_zero' := LinearMap.ext fun f => Subtype.ext (map_zero (envelopingDerivativeLinear hp (sm f)))
      map_add' X Y := LinearMap.ext fun f => Subtype.ext (map_add (envelopingDerivativeLinear hp (sm f)) X Y)
      commutes' a := LinearMap.ext fun f => Subtype.ext (by
        change envelopingDerivative p (algebraMap ℂ (EnvelopingAlgebra K r) a) f.val = a • f.val
        rw [show algebraMap ℂ (EnvelopingAlgebra K r) a = a • 1 by rw [Algebra.smul_def, mul_one]]
        exact (map_smul (envelopingDerivativeLinear hp (sm f)) a 1).trans (congrArg (a • ·) (hone f))) }

private theorem inducingSection_comp_mul_right (f : S) (y : E) :
    (fun x => f.val (x * y)) ∈ S := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨hind, hrat⟩ := Submodule.mem_inf.mp f.property
  obtain ⟨hcont, hsm, hlevel, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ χ f.val).mp hind
  have hrat := (mem_rationalTorusInvariantFunctions σ f.val).mp hrat
  refine Submodule.mem_inf.mpr ⟨(mem_borelInducedFunctions p U _ _ χ (fun q => f.val (q * y))).mpr
    ⟨hcont.comp (continuous_id.mul continuous_const), hsm.comp_mul_right y, hlevel.comp_mul_right y,
      ?_, ?_⟩, (mem_rationalTorusInvariantFunctions σ _).mpr ?_⟩
  · intro m e
    simpa only [← mul_assoc] using htor m (e * y)
  · intro a b hab x e
    simpa only [← mul_assoc] using hunip hab x (e * y)
  · intro t e
    simpa only [← mul_assoc] using hrat t (e * y)

set_option maxHeartbeats 600000 in
/-- Evaluation at the identity on the Kazhdan–Patterson inducing space is an
eigenfunctional for each element of the archimedean enveloping center. -/
theorem kpEisensteinSections_centerEvaluation (z : Z) :
    letI := D.adelicTopology
    ∃ a : ℂ, ∀ f ∈ S, envelopingDerivative p (centerInclusion K r z) f 1 = a * f 1 := by
  let := D.adelicTopology
  let ρ := inducingSectionEnvelopingAction D σ c hOpen hπ hA hσ χ
  let π : L →ₗ⁅ℂ⁆ Module.End ℂ S := ρ.toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)
  let ℓ : S →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.val 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hρ : Langlands.Archimedean.envelopingAction π = ρ :=
    (UniversalEnvelopingAlgebra.lift ℂ («L» := L) (A := Module.End ℂ S)).apply_symm_apply ρ
  have hscalar (X : V) (a : ℂ)
      (hX : ∀ f : S, envelopingDerivative p (archimedeanMatrixGenerator X) f.val 1 = a * f.val 1) :
      ℓ ∘ₗ π (complexify K r ((realLieAlgebraToMatrix K r).symm X)) = a • ℓ :=
    LinearMap.ext hX
  obtain ⟨μ, hdiag⟩ := kpEisensteinSections_diagonalGenerator_eval_one D σ c hOpen hπ hA hσ
    (χ := χ) weightDiagonal
  have hH : ℓ ∘ₗ π weightLieElement = μ • ℓ :=
    hscalar _ μ (fun f => hdiag f.val f.property)
  have htmul (a : ℂ) (X : V) :
      a ⊗ₜ[ℝ] (realLieAlgebraToMatrix K r).symm X =
        a • complexify K r ((realLieAlgebraToMatrix K r).symm X) := by
    rw [ArchimedeanGL.complexify_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hdec : decSubmodule π ℓ (loweringElements K r) = ⊤ := by
    rw [eq_top_iff]
    rintro Y -
    induction Y using TensorProduct.inductionOn with
    | add Y Y' hY hY' => exact Submodule.add_mem _ hY hY'
    | tmul a X =>
      let M := realLieAlgebraToMatrix K r X
      have hX : X = ∑ i, ∑ j, (realLieAlgebraToMatrix K r).symm (Matrix.single i j (M i j)) := by
        apply (realLieAlgebraToMatrix K r).injective
        simp only [map_sum, LinearEquiv.apply_symm_apply]
        exact Matrix.matrix_eq_sum_single M
      rw [hX, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rcases lt_trichotomy j i with hji | hij | hij
      · exact subset_decSubmodule π ℓ _ ⟨i, j, a, M i j, hji, rfl⟩
      · subst j
        have hs := kpEisensteinSections_diagonalGenerator_eval_one D σ c hOpen hπ hA hσ
          (χ := χ) (Pi.single i (M i i))
        rw [Matrix.diagonal_single] at hs
        obtain ⟨b, hb⟩ := hs
        rw [htmul]
        apply (scalarSubmodule_le_decSubmodule π ℓ _)
        exact Submodule.smul_mem _ a ⟨b, hscalar _ b (fun f => hb f.val f.property)⟩
      · rw [htmul]
        apply (scalarSubmodule_le_decSubmodule π ℓ _)
        exact Submodule.smul_mem _ a ⟨0, hscalar _ 0 (fun f => by
          rw [zero_mul]
          exact kpEisensteinSection_upperGenerator_eval_one D σ c hOpen hπ hA hσ f.property hij _ )⟩
  obtain ⟨a, ha⟩ := exists_comp_envelopingAction_eq_smul weightLieElement μ hH
    weightLieElement_bracket_lowering (fun X => (mem_decSubmodule π ℓ _).mp (hdec ▸ Submodule.mem_top))
    z.property
  rw [hρ] at ha
  exact ⟨a, fun f hf => LinearMap.congr_fun ha ⟨f, hf⟩⟩

/-- The orbit of an inducing section under the enveloping center spans a
finite-dimensional space of functions. -/
theorem kpEisensteinSection_isCenterFinite {f : E → ℂ} (hf : f ∈ S) :
    letI := D.adelicTopology
    IsCenterFinite p f := by
  classical
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let ad := ArchimedeanGL.centerConjugationHom K r
  let I := ad.range
  have : Finite I := ArchimedeanGL.finite_range_centerConjugationHom K r
  let : Fintype I := Fintype.ofFinite _
  let i (e : E) : I := ⟨ad (AdelicGL.infinite K r (p e)), ⟨_, rfl⟩⟩
  let φ (k : I) (e : E) : ℂ := if i e = k then f e else 0
  let a (z : Z) := (kpEisensteinSections_centerEvaluation D σ c hOpen hπ hA hσ χ z).choose
  have ha (z : Z) (f' : S) : envelopingDerivative p (centerInclusion K r z) f'.val 1 =
      a z * f'.val 1 :=
    (kpEisensteinSections_centerEvaluation D σ c hOpen hπ hA hσ χ z).choose_spec
      f'.val f'.property
  have heval (z : Z) (e : E) :
      envelopingDerivative p (centerInclusion K r z) f e = a ((i e).val z) * f e := by
    let f' : S := ⟨fun x => f (x * e),
      inducingSection_comp_mul_right D σ c hOpen hπ hA hσ χ ⟨f, hf⟩ e⟩
    have hcov := envelopingDerivative_comp_mul_right
      (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
      (inducingSection_smooth D σ c hOpen hπ hA hσ χ ⟨f, hf⟩) (centerInclusion K r z) e 1
    rw [← ArchimedeanGL.centerInclusion_centerConjugation, one_mul] at hcov
    change envelopingDerivative p (centerInclusion K r ((i e).val z)) f'.val 1 =
      envelopingDerivative p (centerInclusion K r z) f e at hcov
    exact hcov.symm.trans (by simpa only [f', one_mul] using ha ((i e).val z) f')
  let W := Submodule.span ℂ (Set.range φ)
  have hW : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
  have hle : Submodule.span ℂ (Set.range fun z : Z => envelopingDerivative p (centerInclusion K r z) f) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    have hsum : envelopingDerivative p (centerInclusion K r z) f = ∑ k : I, a (k.val z) • φ k := by
      funext e
      rw [heval]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, mul_ite]
    change envelopingDerivative p (centerInclusion K r z) f ∈ W
    rw [hsum]
    exact Submodule.sum_mem W fun k _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨k, rfl⟩)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

variable {ε : A →* ℂˣ} {l : Fin r → ℝ}

include hOpen hπ hA hσ in
private theorem summable_kpEisenstein_terms
    (hχ : IsKPEisensteinCharacter D c σ ε χ) (hl : IsKPEisensteinExponent D c χ l)
    (hdom : IsKPEisensteinDominant l) (f : S) (e : E) :
    Summable fun q : RationalParabolicCosets K (BlockShape.singletons r) => f.val (σ (Quotient.out q) * e) := by
  let := D.adelicTopology
  obtain ⟨b, hb, hbound⟩ := exists_kpEisensteinSummableMajorant_of_sphericalBound
    D hOpen hπ σ hσ hdom
    (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hχ hl f.property)
    {e} isCompact_singleton
  exact (hb.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun q => hbound q e (Set.mem_singleton e))).of_norm

private def kpEisensteinSeriesLinear
    (hχ : IsKPEisensteinCharacter D c σ ε χ) (hl : IsKPEisensteinExponent D c χ l)
    (hdom : IsKPEisensteinDominant l) : S →ₗ[ℂ] (E → ℂ) where
  toFun f := kpEisensteinSeries D σ f.val
  map_add' f g := by
    funext e
    exact (summable_kpEisenstein_terms D σ c hOpen hπ hA hσ χ hχ hl hdom f e).tsum_add
      (summable_kpEisenstein_terms D σ c hOpen hπ hA hσ χ hχ hl hdom g e)
  map_smul' a f := by
    funext e
    change (∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      a * f.val (σ (Quotient.out q) * e)) = a * ∑' q : RationalParabolicCosets K (BlockShape.singletons r),
      f.val (σ (Quotient.out q) * e)
    exact tsum_mul_left

/-- In the strict chamber the Eisenstein series is finite under the
archimedean enveloping center. -/
theorem kpEisensteinSeries_isCenterFinite
    (hχ : IsKPEisensteinCharacter D c σ ε χ) (hl : IsKPEisensteinExponent D c χ l)
    (hdom : IsKPEisensteinDominant l) {f : E → ℂ} (hf : f ∈ S) :
    letI := D.adelicTopology
    IsCenterFinite p (kpEisensteinSeries D σ f) := by
  let := D.adelicTopology
  let δ (z : Z) : S := ⟨envelopingDerivative p (centerInclusion K r z) f,
    kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ (centerInclusion K r z) hf⟩
  let W := Submodule.span ℂ (Set.range δ)
  let j : S →ₗ[ℂ] E → ℂ := Submodule.subtype S
  have hW : W.map j = Submodule.span ℂ
      (Set.range fun z : Z => envelopingDerivative p (centerInclusion K r z) f) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hfin : FiniteDimensional ℂ (W.map j) := hW.symm ▸
    kpEisensteinSection_isCenterFinite D σ c hOpen hπ hA hσ χ hf
  let e := Submodule.equivMapOfInjective j Subtype.val_injective W
  have : FiniteDimensional ℂ W := FiniteDimensional.of_injective e.toLinearMap e.injective
  let T := kpEisensteinSeriesLinear D σ c hOpen hπ hA hσ χ hχ hl hdom
  have hT : W.map T = Submodule.span ℂ
      (Set.range fun z : Z => envelopingDerivative p (centerInclusion K r z) (kpEisensteinSeries D σ f)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span ℂ)
    apply congrArg Set.range
    funext z
    exact ((kpEisensteinSeries_hasDifferentialLaw D σ c hOpen hπ hA hσ hχ hl hdom hf).2 _).symm
  change FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun z : Z => envelopingDerivative p (centerInclusion K r z) (kpEisensteinSeries D σ f)))
  exact hT ▸ (inferInstance : FiniteDimensional ℂ (W.map T))

/-- The inducing sections, and their Eisenstein series in the strict chamber,
span finite-dimensional orbits under the archimedean enveloping center. -/
def HasKPEisensteinCenterFiniteness : Prop :=
  letI := D.adelicTopology
  ∀ f ∈ S, IsCenterFinite p f ∧
    ∀ (ε : A →* ℂˣ) (l : Fin r → ℝ), IsKPEisensteinCharacter D c σ ε χ →
      IsKPEisensteinExponent D c χ l → IsKPEisensteinDominant l →
      IsCenterFinite p (kpEisensteinSeries D σ f)

theorem hasKPEisensteinCenterFiniteness :
    HasKPEisensteinCenterFiniteness D σ c hOpen hπ hA hσ χ := by
  intro f hf
  exact ⟨kpEisensteinSection_isCenterFinite D σ c hOpen hπ hA hσ χ hf,
    fun _ _ hχ hl hdom =>
      kpEisensteinSeries_isCenterFinite D σ c hOpen hπ hA hσ χ hχ hl hdom hf⟩

end Langlands.KazhdanPatterson
