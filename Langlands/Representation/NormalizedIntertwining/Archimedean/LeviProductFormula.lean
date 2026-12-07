import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInvariance

/-!
# The Levi product transform on sums of block products

If a smooth function `h` on `GL_N(F)` restricts on the block Levi to a finite sum of products
`m ↦ ∑_t ∏_i w_{t,i}(m_i)` of smooth functions of the blocks, then the right derivatives of `h`
along a Levi word act factorwise on the restriction, and the Levi product transform of `h` restricts
to `m ↦ ∑_t ∏_i T_i(w_{t,i})(m_i)`, where `T_i` is the transform of block `i`. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Topology
open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- A product of functions of the blocks at `m · mulSingle l a`. -/
theorem prod_mul_mulSingle (v : ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ) (m : B.Levi F)
    (l : Fin B.length) (a : Langlands.GeneralLinear (B.size l) F) :
    ∏ i, v i ((m * Pi.mulSingle l a : B.Levi F) i) =
      (∏ i ∈ Finset.univ.erase l, v i (m i)) * v l (m l * a) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi), mul_one]
  · rw [Pi.mul_apply, Pi.mulSingle_eq_same]

/-- A product of functions of the blocks, one of them replaced. -/
theorem prod_update_apply (v : ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ) (m : B.Levi F)
    (l : Fin B.length) (u : Langlands.GeneralLinear (B.size l) F → ℂ) :
    ∏ i, Function.update v l u i (m i) = (∏ i ∈ Finset.univ.erase l, v i (m i)) * u (m l) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem contMDiff_update {v : ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ}
    (hv : ∀ i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (v i)) (l : Fin B.length)
    {u : Langlands.GeneralLinear (B.size l) F → ℂ}
    (hu : ContMDiff (matrixModel F (B.size l)) 𝓘(ℝ, ℂ) ∞ u) :
    ∀ i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (Function.update v l u i) := by
  intro i
  by_cases hi : i = l
  · subst hi
    rw [Function.update_self]
    exact hu
  · rw [Function.update_of_ne hi]
    exact hv i

section Derivatives

variable {T : Type*} [Fintype T] {h : Langlands.GeneralLinear N F → ℂ}
  (hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h)
  (w : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ)
  (hw : ∀ t i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w t i)) (a : T → ℂ)

include hh hw in
/-- The right derivative along a direction of one diagonal block acts on the block factor. -/
theorem rightDerivative_blockLieEmbedding_leviEmbedding
    (hprod : ∀ m : B.Levi F, h (B.leviEmbedding F m) = ∑ t, a t * ∏ i, w t i (m i))
    (l : Fin B.length) (Y : Matrix (Fin (B.size l)) (Fin (B.size l)) F) (m : B.Levi F) :
    rightDerivative (matrixModel F N) (blockLieEmbedding B l Y) h (B.leviEmbedding F m) =
      ∑ t, a t * ∏ i, Function.update (w t) l
        (rightDerivative (matrixModel F (B.size l)) Y (w t l)) i (m i) := by
  rw [rightDerivative_eq_deriv hh]
  have hcurve : (fun u => h (B.leviEmbedding F m * expCurve F (blockLieEmbedding B l Y) u)) =
      fun u => ∑ t, a t * ((∏ i ∈ Finset.univ.erase l, w t i (m i)) *
        w t l (m l * expCurve F Y u)) := by
    funext u
    rw [expCurve_blockLieEmbedding, ← map_mul, hprod]
    exact Finset.sum_congr rfl fun t _ => by rw [prod_mul_mulSingle (w t) m l _]
  rw [hcurve]
  have hd : HasDerivAt (fun u => ∑ t, a t * ((∏ i ∈ Finset.univ.erase l, w t i (m i)) *
        w t l (m l * expCurve F Y u)))
      (∑ t, a t * ((∏ i ∈ Finset.univ.erase l, w t i (m i)) *
        rightDerivative (matrixModel F (B.size l)) Y (w t l) (m l))) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) (A := fun t u =>
      a t * ((∏ i ∈ Finset.univ.erase l, w t i (m i)) * w t l (m l * expCurve F Y u)))
      fun t _ => ?_
    have h1 := hasDerivAt_apply_mul_expCurve (hw t l) (m l) Y 0
    rw [expCurve_zero, mul_one] at h1
    exact (h1.const_mul _).const_mul _
  rw [hd.deriv]
  exact Finset.sum_congr rfl fun t _ => by rw [prod_update_apply (w t) m l _]

include hh hw in
/-- Iterated right derivatives along a word of one diagonal block act on the block factor. -/
theorem iteratedRightDerivative_blockWord_leviEmbedding
    (hprod : ∀ m : B.Levi F, h (B.leviEmbedding F m) = ∑ t, a t * ∏ i, w t i (m i))
    (l : Fin B.length) :
    ∀ (E : List (Matrix (Fin (B.size l)) (Fin (B.size l))  F)) (m : B.Levi F),
      iteratedRightDerivative F (E.map (blockLieEmbedding B l)) h (B.leviEmbedding F m) =
        ∑ t, a t * ∏ i, Function.update (w t) l (iteratedRightDerivative F E (w t l)) i (m i)
  | [], m => by
    change h (B.leviEmbedding F m) = ∑ t, a t * ∏ i, Function.update (w t) l (w t l) i (m i)
    simp only [Function.update_eq_self]
    exact hprod m
  | Y :: E, m => by
    have ih := iteratedRightDerivative_blockWord_leviEmbedding hprod l E
    have h1 := rightDerivative_blockLieEmbedding_leviEmbedding
      (contMDiff_iteratedRightDerivative hh (E.map (blockLieEmbedding B l)))
      (fun t => Function.update (w t) l (iteratedRightDerivative F E (w t l)))
      (fun t => contMDiff_update (hw t) l (contMDiff_iteratedRightDerivative (hw t l) E))
      a ih l Y m
    simp only [Function.update_self, Function.update_idem] at h1
    exact h1

include hh hw in
/-- Iterated right derivatives along the Levi word of block words act factorwise on a sum of
block products. -/
theorem iteratedRightDerivative_leviWord_leviEmbedding
    (hprod : ∀ m : B.Levi F, h (B.leviEmbedding F m) = ∑ t, a t * ∏ i, w t i (m i))
    (E : ∀ i : Fin B.length, List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (m : B.Levi F) :
    iteratedRightDerivative F (leviWord B E) h (B.leviEmbedding F m) =
      ∑ t, a t * ∏ i, iteratedRightDerivative F (E i) (w t i) (m i) := by
  have key : ∀ (is : List (Fin B.length)), is.Nodup → ∀ {h : Langlands.GeneralLinear N F → ℂ},
      ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h →
      ∀ (w : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ),
      (∀ t i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w t i)) →
      (∀ m : B.Levi F, h (B.leviEmbedding F m) = ∑ t, a t * ∏ i, w t i (m i)) →
      ∀ m : B.Levi F,
        iteratedRightDerivative F (is.flatMap fun i => (E i).map (blockLieEmbedding B i)) h
          (B.leviEmbedding F m) =
        ∑ t, a t * ∏ i, (if i ∈ is then iteratedRightDerivative F (E i) (w t i) else w t i) (m i) := by
    intro is
    induction is with
    | nil =>
      intro _ h _ w _ hprod m
      simp only [List.flatMap_nil, List.not_mem_nil, ↓reduceIte]
      exact hprod m
    | cons i₀ is ih =>
      intro hnd h hh w hw hprod m
      have hi₀ : i₀ ∉ is := (List.nodup_cons.mp hnd).1
      have hnd' : is.Nodup := (List.nodup_cons.mp hnd).2
      let w'' : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ := fun t i =>
        if i ∈ is then iteratedRightDerivative F (E i) (w t i) else w t i
      have hw'' : ∀ t i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w'' t i) := by
        intro t i
        by_cases hi : i ∈ is
        · simp only [w'', hi, ↓reduceIte]
          exact contMDiff_iteratedRightDerivative (hw t i) (E i)
        · simp only [w'', hi, ↓reduceIte]
          exact hw t i
      have hB := contMDiff_iteratedRightDerivative hh
        (is.flatMap fun i => (E i).map (blockLieEmbedding B i))
      have h1 := iteratedRightDerivative_blockWord_leviEmbedding hB w'' hw'' a
        (fun m => ih hnd' hh w hw hprod m) i₀ (E i₀) m
      have happ : iteratedRightDerivative F
          ((i₀ :: is).flatMap fun i => (E i).map (blockLieEmbedding B i)) h =
          iteratedRightDerivative F ((E i₀).map (blockLieEmbedding B i₀))
            (iteratedRightDerivative F
              (is.flatMap fun i => (E i).map (blockLieEmbedding B i)) h) := by
        rw [List.flatMap_cons]
        unfold iteratedRightDerivative
        rw [List.foldr_append]
      rw [happ, h1]
      refine Finset.sum_congr rfl fun t _ => congrArg (a t * ·) ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, w'', hi₀, List.mem_cons_self, ↓reduceIte]
      · rw [Function.update_of_ne hi]
        simp only [w'', List.mem_cons, hi, false_or]
  have h2 := key (List.finRange B.length) (List.nodup_finRange _) hh w hw hprod m
  simp only [List.mem_finRange, ↓reduceIte] at h2
  exact h2

end Derivatives

section Transform

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

variable (B) in
/-- The Levi product transform of a smooth function whose restriction to the block Levi is a sum of
products of smooth functions of the blocks restricts to the sum of the products of the block
transforms. -/
theorem leviDistributionTransform_leviEmbedding {r : Fin B.length → ℕ}
    (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
    (hν : ∀ i j, IsFiniteMeasure (ν i j))
    {T : Type*} [Fintype T] {h : Langlands.GeneralLinear N F → ℂ}
    (hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h)
    (w : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ)
    (hw : ∀ t i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w t i))
    (a : T → ℂ) (hprod : ∀ m : B.Levi F, h (B.leviEmbedding F m) = ∑ t, a t * ∏ i, w t i (m i))
    (m : B.Levi F) :
    leviDistributionTransform B D c ν h (B.leviEmbedding F m) =
      ∑ t, a t * ∏ i, distributionTransform F (D i) (c i) (ν i) (w t i) (m i) := by
  have := fun n => compactSpace_unitaryCompact (F := F) n
  have := fun n => secondCountableTopology_unitaryCompact (F := F) n
  let R := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
  let w' : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ := fun t i =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) (m i) (w t i)
  have hw' : ∀ t i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w' t i) :=
    fun t i => (hw t i).comp contMDiff_mul_right
  have hprod' : ∀ m' : B.Levi F, R (B.leviEmbedding F m) h (B.leviEmbedding F m') =
      ∑ t, a t * ∏ i, w' t i (m' i) := by
    intro m'
    change h (B.leviEmbedding F m' * B.leviEmbedding F m) = _
    rw [← map_mul, hprod]
    rfl
  have hRh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (R (B.leviEmbedding F m) h) :=
    hh.comp contMDiff_mul_right
  -- the factors of the integrands
  let φ : (∀ i, Fin (r i)) → T → ∀ i, unitaryCompact F (B.size i) → ℂ := fun j t i k =>
    iteratedRightDerivative F (D i (j i)) (w' t i) (k : Langlands.GeneralLinear (B.size i) F)
  have hφc : ∀ j t i, Continuous (φ j t i) := fun j t i =>
    (contMDiff_iteratedRightDerivative (hw' t i) (D i (j i))).continuous.comp
      continuous_subtype_val
  have hint : ∀ j, ∫ k, iteratedRightDerivative F (leviWord B fun i => D i (j i))
      (R (B.leviEmbedding F m) h)
      (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
      ∂(Measure.pi fun i => ν i (j i)) = ∑ t, a t * ∏ i, ∫ k, φ j t i k ∂(ν i (j i)) := by
    intro j
    have := fun i => hν i (j i)
    have hpt : ∀ k : (∀ i, unitaryCompact F (B.size i)),
        iteratedRightDerivative F (leviWord B fun i => D i (j i)) (R (B.leviEmbedding F m) h)
          (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F)) =
        ∑ t, a t * ∏ i, φ j t i (k i) := fun k =>
      iteratedRightDerivative_leviWord_leviEmbedding hRh w' hw' a hprod' _ _
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul]
      exact congrArg (a t * ·) (integral_fintype_prod_eq_prod (φ j t))
    · intro t _
      have hc : Continuous fun k : (∀ i, unitaryCompact F (B.size i)) =>
          a t * ∏ i, φ j t i (k i) :=
        continuous_const.mul
          (continuous_finsetProd _ fun i _ => (hφc j t i).comp (continuous_apply i))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∑ j : (∀ i, Fin (r i)), (∏ i, c i (j i)) * ∫ k, iteratedRightDerivative F
      (leviWord B fun i => D i (j i)) (R (B.leviEmbedding F m) h)
      (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
      ∂(Measure.pi fun i => ν i (j i)) = _
  simp_rw [hint, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [distributionTransform]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ), Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib, mul_left_comm]

end Transform

end Langlands.NormalizedIntertwining.Archimedean
