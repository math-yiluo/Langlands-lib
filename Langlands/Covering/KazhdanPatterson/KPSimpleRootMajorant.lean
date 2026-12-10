import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.RealPermutationObstruction
import Langlands.Covering.GenuineBorelSimpleRootLift
import Langlands.Covering.KazhdanPatterson.IntervalPermutations
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningMajorant
import Langlands.Global.AdelicGindikinKarpelevich
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPComplexPolarMellin

/-! # Spherical majorants in a simple-root convergence chamber -/

noncomputable section

open Matrix MeasureTheory NumberField Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight Langlands.Global.AdelicGindikinKarpelevich
open scoped NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson

open private glCoordinateEmbedding_permutation from Langlands.Covering.KazhdanPatterson.RealPermutationObstruction

private theorem coordinateMatrixEmbedding_apply_sum {R : Type*} [CommRing R] {m r : ℕ}
    (e : Fin m ↪ Fin r) (A : Matrix (Fin m) (Fin m) R)
    (i j : Fin m ⊕ ((range e)ᶜ : Set (Fin r))) :
    coordinateMatrixEmbedding e A (coordinateSumEquiv e i) (coordinateSumEquiv e j) =
      fromBlocks A 0 0 1 i j := by
  change (fromBlocks A 0 0 1).reindex (coordinateSumEquiv e) (coordinateSumEquiv e) _ _ = _
  simp

private theorem map_glCoordinateEmbedding {R S : Type*} [CommRing R] [CommRing S] {m r : ℕ}
    (e : Fin m ↪ Fin r) (φ : R →+* S) (g : Langlands.GeneralLinear m R) :
    Matrix.GeneralLinearGroup.map φ (glCoordinateEmbedding e g) =
      glCoordinateEmbedding e (Matrix.GeneralLinearGroup.map φ g) := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := (coordinateSumEquiv e).surjective i
  obtain ⟨j, rfl⟩ := (coordinateSumEquiv e).surjective j
  change φ (coordinateMatrixEmbedding e g.val _ _) =
    coordinateMatrixEmbedding e (φ.mapMatrix g.val) _ _
  rw [coordinateMatrixEmbedding_apply_sum, coordinateMatrixEmbedding_apply_sum]
  cases i <;> cases j <;> simp [Matrix.one_apply]

private theorem coordinateMatrixEmbedding_entries_mem {R : Type*} [CommRing R] {m r : ℕ}
    (e : Fin m ↪ Fin r) (O : Subring R) (A : Matrix (Fin m) (Fin m) R)
    (hA : ∀ i j, A i j ∈ O) (i j : Fin r) : coordinateMatrixEmbedding e A i j ∈ O := by
  obtain ⟨i, rfl⟩ := (coordinateSumEquiv e).surjective i
  obtain ⟨j, rfl⟩ := (coordinateSumEquiv e).surjective j
  rw [coordinateMatrixEmbedding_apply_sum]
  cases i <;> cases j <;> simp [Matrix.one_apply, hA, apply_ite]

private theorem glCoordinateEmbedding_mem_upperTriangular {R : Type*} [CommRing R] {m r : ℕ}
    (e : Fin m ↪ Fin r) (he : StrictMono e) {b : Langlands.GeneralLinear m R}
    (hb : b ∈ upperTriangularSubgroup m R) :
    glCoordinateEmbedding e b ∈ upperTriangularSubgroup r R := by
  change b.val.BlockTriangular id at hb
  change (coordinateMatrixEmbedding e b.val).BlockTriangular id
  intro i j hij
  obtain ⟨i, rfl⟩ := (coordinateSumEquiv e).surjective i
  obtain ⟨j, rfl⟩ := (coordinateSumEquiv e).surjective j
  rw [coordinateMatrixEmbedding_apply_sum]
  rcases i with i | i <;> rcases j with j | j
  · exact hb (he.lt_iff_lt.mp hij)
  · rfl
  · rfl
  · have hne : i ≠ j := fun h => (ne_of_gt hij) (congrArg (coordinateSumEquiv e ∘ Sum.inr) h)
    simp [hne]

variable {K : Type*} [Field K] [NumberField K] {m r : ℕ}

private theorem glCoordinateEmbedding_mem_standardCompact (e : Fin m ↪ Fin r)
    {g : AdelicGL K m} (hg : g ∈ standardCompact K m) :
    glCoordinateEmbedding e g ∈ standardCompact K r := by
  rw [mem_standardCompact_iff] at hg ⊢
  constructor
  · change Matrix.GeneralLinearGroup.map _ (glCoordinateEmbedding e g) ∈ standardInfiniteCompact K r
    rw [map_glCoordinateEmbedding, mem_standardInfiniteCompact_iff]
    have h := (mem_standardInfiniteCompact_iff K m _).mp hg.1
    constructor
    · intro v
      change (Matrix.GeneralLinearGroup.map (realCoord v) (Matrix.GeneralLinearGroup.map
        (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom
          (glCoordinateEmbedding e (AdelicGL.infinite K m g)))).val ∈ _
      rw [map_glCoordinateEmbedding, map_glCoordinateEmbedding]
      exact glCoordinateEmbedding_mem_unitaryCompact e (h.1 v)
    · intro v
      change (Matrix.GeneralLinearGroup.map (complexCoord v) (Matrix.GeneralLinearGroup.map
        (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom
          (glCoordinateEmbedding e (AdelicGL.infinite K m g)))).val ∈ _
      rw [map_glCoordinateEmbedding, map_glCoordinateEmbedding]
      exact glCoordinateEmbedding_mem_unitaryCompact e (h.2 v)
  · change Matrix.GeneralLinearGroup.map _ (glCoordinateEmbedding e g) ∈ FiniteAdelicGL.standardIntegral K r
    rw [map_glCoordinateEmbedding]
    let b := AdelicGL.finite K m g
    have hg' := hg.2
    change (∀ i j, b.val i j ∈ FiniteAdelicGL.integralAdeles K) ∧
      (∀ i j, b⁻¹.val i j ∈ FiniteAdelicGL.integralAdeles K) at hg'
    change (∀ i j, (glCoordinateEmbedding e b).val i j ∈ FiniteAdelicGL.integralAdeles K) ∧
      (∀ i j, (glCoordinateEmbedding e b)⁻¹.val i j ∈ FiniteAdelicGL.integralAdeles K)
    refine ⟨coordinateMatrixEmbedding_entries_mem e _ _ hg'.1, ?_⟩
    rw [← map_inv]
    exact coordinateMatrixEmbedding_entries_mem e _ _ hg'.2

/-- Insertion along increasing coordinates pulls back a spherical weight by restriction
of its exponent to the inserted block. -/
theorem iwasawaWeight_glCoordinateEmbedding (e : Fin m ↪ Fin r) (he : StrictMono e)
    (s : Fin r → ℝ) (g : AdelicGL K m) :
    iwasawaWeight K r s (glCoordinateEmbedding e g) = iwasawaWeight K m (s ∘ e) g := by
  obtain ⟨b, k, hg, hb, hk⟩ := exists_isStandardIwasawaFactorization K m g
  let b₀ : upperTriangularSubgroup m (Adeles K) := ⟨b, hb⟩
  let b₁ : upperTriangularSubgroup r (Adeles K) :=
    ⟨glCoordinateEmbedding e b, glCoordinateEmbedding_mem_upperTriangular e he hb⟩
  let k₀ : standardCompact K m := ⟨k, hk⟩
  let k₁ : standardCompact K r := ⟨glCoordinateEmbedding e k,
    glCoordinateEmbedding_mem_standardCompact e hk⟩
  rw [hg, map_mul]
  change iwasawaWeight K r s (b₁.val * k₁.val) = iwasawaWeight K m (s ∘ e) (b₀.val * k₀.val)
  rw [iwasawaWeight_borel_mul_compact, iwasawaWeight_borel_mul_compact]
  calc
    _ = ∏ i ∈ Finset.univ.map e, (((upperTriangularNorm K r i b₁ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ s i := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have hir : i ∉ range e := by simpa using hi
      have hd : upperTriangularDiagonal K r b₁ i = 1 := by
        apply Units.ext
        change coordinateMatrixEmbedding e b.val i i = 1
        let j : ((range e)ᶜ : Set (Fin r)) := ⟨i, hir⟩
        change coordinateMatrixEmbedding e b.val
          (coordinateSumEquiv e (Sum.inr j)) (coordinateSumEquiv e (Sum.inr j)) = 1
        rw [coordinateMatrixEmbedding_apply_sum, fromBlocks_apply₂₂, one_apply_eq]
      change (((IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b₁ i) : ℝ≥0ˣ) : ℝ≥0) : ℝ)
        ^ s i = 1
      rw [hd, map_one, Units.val_one, NNReal.coe_one, Real.one_rpow]
    _ = _ := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      have hd : upperTriangularDiagonal K r b₁ (e i) = upperTriangularDiagonal K m b₀ i := by
        apply Units.ext
        change coordinateMatrixEmbedding e b.val (e i) (e i) = b.val i i
        exact coordinateMatrixEmbedding_apply_inside e b.val i i
      change (((IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b₁ (e i)) : ℝ≥0ˣ) : ℝ≥0) : ℝ)
        ^ s (e i) =
          (((IdeleAbsoluteValue.full K (upperTriangularDiagonal K m b₀ i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ s (e i)
      rw [hd]

private theorem simpleReflection_inversions_inv {k k' : Fin r} (hk : k.val + 1 = k'.val) :
    permutationInversions r (simpleReflection k k')⁻¹ = {(k, k')} := by
  rw [show (simpleReflection k k')⁻¹ = Equiv.swap k k' from Equiv.swap_inv k k',
    permutationInversions_adjacentSwap hk]

/-- The unique inversion coordinate of an adjacent reflection. -/
def simpleReflectionInversionIndex {k k' : Fin r} (hk : k.val + 1 = k'.val) :
    permutationInversions r (simpleReflection k k')⁻¹ :=
  ⟨(k, k'), by rw [simpleReflection_inversions_inv hk]; exact Finset.mem_singleton_self _⟩

theorem eq_simpleReflectionInversionIndex {k k' : Fin r} (hk : k.val + 1 = k'.val)
    (i : permutationInversions r (simpleReflection k k')⁻¹) :
    i = simpleReflectionInversionIndex hk := by
  apply Subtype.ext
  change i.val = (k, k')
  simpa only [simpleReflection_inversions_inv hk, Finset.mem_singleton] using i.property

private theorem borelMatrixUpperUnipotent_simpleReflection {R : Type*} [CommRing R]
    {k k' : Fin r} (hk : k.val + 1 = k'.val)
    (Y : permutationInversions r (simpleReflection k k')⁻¹ → R) :
    (borelMatrixUpperUnipotent (weylInversionMatrix (simpleReflection k k') Y)).val.val =
      Matrix.transvection k k' (Y (simpleReflectionInversionIndex hk)) := by
  have hlt : k < k' := by change k.val < k'.val; omega
  ext i j
  rw [borelMatrixUpperUnipotent_entry, transvection, Matrix.add_apply, Matrix.one_apply]
  by_cases h : (i, j) = (k, k')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [ite_eq_left hlt, ite_eq_right hlt.ne, zero_add, single_apply_same]
    have hm : (i, j) ∈ permutationInversions r (simpleReflection i j)⁻¹ :=
      (simpleReflectionInversionIndex hk).property
    rw [weylInversionMatrix, Matrix.of_apply, dite_eq_left hm]
    rfl
  · have hm : (i, j) ∉ permutationInversions r (simpleReflection k k')⁻¹ := by
      rwa [simpleReflection_inversions_inv hk, Finset.mem_singleton]
    have hs : ¬ (k = i ∧ k' = j) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
    rw [single_apply_of_ne _ _ _ _ _ hs, add_zero]
    simp only [weylInversionMatrix, Matrix.of_apply, hm, dite_false]
    by_cases hij : i < j
    · simp [hij, hij.ne]
    · simp [hij]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

private theorem borelIntertwiningIntegrand_identity_spherical (l : Fin r → ℝ)
    (w : Equiv.Perm (Fin r)) (g : AdelicGL K r) (Y : permutationInversions r w⁻¹ → Adeles K) :
    borelIntertwiningIntegrand (UnipotentLiftFamily.identity K r) w
      (kpEisensteinSphericalWeight l) g Y =
    kpEisensteinSphericalWeight l ((permutation r (Adeles K) w)⁻¹ *
      (borelMatrixUpperUnipotent (weylInversionMatrix w Y)).val * g) := by
  rw [borelIntertwiningIntegrand]
  have hu := map_borelUnipotentLift (UnipotentLiftFamily.identity K r) (weylInversionMatrix w Y)
  change borelUnipotentLift (UnipotentLiftFamily.identity K r) (weylInversionMatrix w Y) = _ at hu
  rw [hu]
  change kpEisensteinSphericalWeight l ((AdelicGL.rational K r
    (GroupScheme.GeneralLinear.permGL K w))⁻¹ * _ * g) = _
  rw [permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation]

/-- Along a simple-root orbit the spherical majorant only needs the adjacent
exponent difference. The comparison with rank two applies after any fixed
right translation. -/
theorem integrable_iwasawaWeight_simpleReflection {k k' : Fin r} (hk : k.val + 1 = k'.val)
    (l : Fin r → ℝ) (hl : 1 < l k - l k')
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ) (g : AdelicGL K r) :
    Integrable (fun Y : permutationInversions r (simpleReflection k k')⁻¹ → Adeles K =>
      iwasawaWeight K r (fun i => l i + borelRho r i)
        ((permutation r (Adeles K) (simpleReflection k k'))⁻¹ *
          (borelMatrixUpperUnipotent (weylInversionMatrix (simpleReflection k k') Y)).val * g))
      (Measure.pi fun _ => μ) := by
  let _ : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let _ : μ.IsAddHaarMeasure := hμ.1
  let w := simpleReflection k k'
  let w₂ := simpleReflection (0 : Fin 2) 1
  have hk₂ : (0 : Fin 2).val + 1 = (1 : Fin 2).val := rfl
  let E : permutationInversions 2 w₂⁻¹ ≃ permutationInversions r w⁻¹ :=
    ⟨fun _ => simpleReflectionInversionIndex hk, fun _ => simpleReflectionInversionIndex hk₂,
      fun i => (eq_simpleReflectionInversionIndex hk₂ i).symm,
      fun i => (eq_simpleReflectionInversionIndex hk i).symm⟩
  have hb : k.val + 2 ≤ r := by have := k'.isLt; omega
  let e : Fin 2 ↪ Fin r := intervalCoordinateEmbedding k.val hb
  have he := intervalCoordinateEmbedding_strictMono k.val hb
  have h₀ : e 0 = k := Fin.ext (by simp [e])
  have h₁ : e 1 = k' := Fin.ext (by simpa [e] using hk)
  let a (i : Fin r) := l i + borelRho r i
  let l₂ (i : Fin 2) := a (e i) - borelRho 2 i
  have hl₂ : IsKPEisensteinDominant l₂ := by
    intro i j hij
    have hi : i = 0 := Fin.ext (by have := j.isLt; omega)
    have hj : j = 1 := Fin.ext (by rw [hi] at hij; exact hij)
    subst i
    subst j
    have hr := borelRho_sub_of_succ r hk.symm
    have hr₂ := borelRho_sub_of_succ 2 hk₂.symm
    dsimp only [l₂, a]
    rw [h₀, h₁]
    linarith
  let U₀ := UnipotentLiftFamily.identity K r
  let F₂ := borelIntertwiningIntegrand (UnipotentLiftFamily.identity K 2) w₂
    (kpEisensteinSphericalWeight l₂) 1
  have h₂ : Integrable F₂ (Measure.pi fun _ => μ) :=
    integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight l₂ hl₂ μ hμ w₂ 1
  let Z (Y : permutationInversions r w⁻¹ → Adeles K) : AdelicGL K r :=
    (permutation r (Adeles K) w)⁻¹ * (borelMatrixUpperUnipotent (weylInversionMatrix w Y)).val
  have hmatch (Y : permutationInversions r w⁻¹ → Adeles K) :
      glCoordinateEmbedding e ((permutation 2 (Adeles K) w₂)⁻¹ *
        (borelMatrixUpperUnipotent (weylInversionMatrix w₂ (fun i => Y (E i)))).val) = Z Y := by
    rw [map_mul, map_inv, glCoordinateEmbedding_permutation]
    have hw : coordinatePermutationEmbedding e w₂ = w := by
      simp [w₂, w, simpleReflection, h₀, h₁]
    rw [hw]
    congr 1
    apply Units.ext
    change coordinateMatrixEmbedding e (borelMatrixUpperUnipotent
      (weylInversionMatrix w₂ fun i => Y (E i))).val.val =
      (borelMatrixUpperUnipotent (weylInversionMatrix w Y)).val.val
    rw [borelMatrixUpperUnipotent_simpleReflection hk₂,
      borelMatrixUpperUnipotent_simpleReflection hk, coordinateMatrixEmbedding_transvection, h₀, h₁]
    rfl
  have hbare : Integrable (fun Y => iwasawaWeight K r a (Z Y)) (Measure.pi fun _ => μ) := by
    refine (integrable_comp_reindex μ E h₂).norm.congr (ae_of_all _ fun Y => ?_)
    dsimp only [F₂]
    rw [borelIntertwiningIntegrand_identity_spherical, mul_one, kpEisensteinSphericalWeight,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (iwasawaWeight_pos K 2 _ _)]
    rw [← hmatch Y, iwasawaWeight_glCoordinateEmbedding e he]
    congr 1
    funext i
    exact sub_add_cancel _ _
  have hZ : Continuous Z := by
    have hU := map_borelUnipotentLift U₀
    change ∀ X, borelUnipotentLift U₀ X = (borelMatrixUpperUnipotent X).val at hU
    simpa only [Z, ← hU, Pi.mul_def, Function.comp_apply] using
      continuous_const.mul ((continuous_borelUnipotentLift U₀).comp (continuous_weylInversionMatrix w))
  obtain ⟨M, _, hM⟩ := exists_iwasawaWeight_mul_le_of_isCompact K r a (isCompact_singleton (x := g))
  refine (hbare.const_mul M).mono'
    (((continuous_iwasawaWeight K r a).comp (hZ.mul continuous_const)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun Y => by
    rw [Real.norm_eq_abs, abs_of_pos (iwasawaWeight_pos K r _ _)]
    exact hM (Z Y) g (mem_singleton g)

/-- The simple-root majorant on an adelic cover is the pullback of the
linear majorant along its projection. -/
theorem integrable_iwasawaWeight_simpleReflection_comp
    {E : Type*} [Group E] [TopologicalSpace E]
    {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
    {k k' : Fin r} (hk : k.val + 1 = k'.val) (l : Fin r → ℝ) (hl : 1 < l k - l k')
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ) (g : E) :
    Integrable (fun Y : permutationInversions r (simpleReflection k k')⁻¹ → Adeles K =>
      iwasawaWeight K r (fun i => l i + borelRho r i)
        (p ((s (GroupScheme.GeneralLinear.permGL K (simpleReflection k k')))⁻¹ *
          borelUnipotentLift U (weylInversionMatrix (simpleReflection k k') Y) * g)))
      (Measure.pi fun _ => μ) := by
  convert integrable_iwasawaWeight_simpleReflection hk l hl μ hμ (p g) using 1
  funext Y
  rw [map_mul, map_mul, map_inv, U.map_rational, map_borelUnipotentLift,
    permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation]

end Langlands.KazhdanPatterson
