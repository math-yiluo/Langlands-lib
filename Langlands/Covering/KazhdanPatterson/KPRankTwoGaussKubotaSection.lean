import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussKubotaFactors
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussWhittakerInduction
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalData
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing

/-! # The finite Whittaker section at a Kubota level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)
open scoped NNReal

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

section Cell

variable {G : Type*} [Group G] {T N L : Subgroup G} {w : G}

/-- The function on `T N w L` obtained from the character on `T` and extended by zero. -/
def kpKubotaTestVector (T N L : Subgroup G) (w : G) (χ : T →* ℂˣ) (g : G) : ℂ := by
  classical
  exact if h : ∃ t : T, ∃ u : N, ∃ k : L, g = (t : G) * u * w * k
    then (χ h.choose : ℂ) else 0

variable {χ : T →* ℂˣ}

private theorem kpKubotaTestVector_apply
    (hconj : ∀ (t : T) (u : N), (t : G)⁻¹ * u * t ∈ N)
    (hW : ∀ k ∈ L, w * k * w⁻¹ ∈ L)
    (hχ : ∀ (t : T) (u : N), (t : G) * u ∈ L → χ t = 1)
    (t : T) (u : N) (k : L) :
    kpKubotaTestVector T N L w χ ((t : G) * u * w * k) = (χ t : ℂ) := by
  have hs : ∃ t' : T, ∃ u' : N, ∃ k' : L,
      (t : G) * u * w * k = (t' : G) * u' * w * k' := ⟨t, u, k, rfl⟩
  rw [kpKubotaTestVector, dite_eq_left hs]
  have hspec := hs.choose_spec
  generalize hs.choose = t' at hspec ⊢
  obtain ⟨u', k', he⟩ := hspec
  let a := t'⁻¹ * t
  let y : N := ⟨((a : G)⁻¹ * (u' : G)⁻¹ * a) * u,
    mul_mem (hconj a u'⁻¹) u.property⟩
  have h : (a : G) * y = w * ((k' : G) * (k : G)⁻¹) * w⁻¹ := by
    calc
      _ = (u' : G)⁻¹ * (t' : G)⁻¹ * ((t : G) * u * w * k) * (k : G)⁻¹ * w⁻¹ := by
        simp only [y, a, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      _ = _ := by rw [he]; group
  have hmem : (a : G) * y ∈ L := by
    rw [h]
    exact hW _ (mul_mem k'.property (inv_mem k.property))
  have ha := hχ a y hmem
  exact congrArg Units.val (inv_mul_eq_one.mp (by simpa only [a, map_mul, map_inv] using ha))

/-- The cell vector transforms on the left by the torus character and is left
invariant under the upper unipotent. -/
theorem kpKubotaTestVector_mul
    (hconj : ∀ (t : T) (u : N), (t : G)⁻¹ * u * t ∈ N)
    (hW : ∀ k ∈ L, w * k * w⁻¹ ∈ L)
    (hχ : ∀ (t : T) (u : N), (t : G) * u ∈ L → χ t = 1)
    (t : T) (u : N) (g : G) :
    kpKubotaTestVector T N L w χ ((t : G) * u * g) =
      (χ t : ℂ) * kpKubotaTestVector T N L w χ g := by
  have hmul (a b : T) (x y : N) (k : L) :
      (a : G) * x * ((b : G) * y * w * k) =
        ((a * b : T) : G) * ((⟨(b : G)⁻¹ * x * b, hconj b x⟩ * y : N) : G) * w * k := by
    simp only [Subgroup.coe_mul]
    group
  by_cases hg : ∃ t' : T, ∃ u' : N, ∃ k : L, g = (t' : G) * u' * w * k
  · obtain ⟨t', u', k, rfl⟩ := hg
    rw [hmul, kpKubotaTestVector_apply hconj hW hχ,
      kpKubotaTestVector_apply hconj hW hχ, map_mul, Units.val_mul]
  · have hg' : ¬∃ t' : T, ∃ u' : N, ∃ k : L, (t : G) * u * g = (t' : G) * u' * w * k := by
      rintro ⟨t', u', k, he⟩
      let u₀ : N := ⟨(t : G) * (u : G)⁻¹ * (t : G)⁻¹,
        by simpa only [Subgroup.coe_inv, inv_inv] using hconj t⁻¹ u⁻¹⟩
      have h : g = ((t⁻¹ : T) : G) * u₀ * ((t : G) * u * g) := by
        simp only [u₀, Subgroup.coe_inv]
        group
      rw [he, hmul] at h
      exact hg ⟨_, _, _, h⟩
    simp only [kpKubotaTestVector, dite_eq_right hg, dite_eq_right hg', mul_zero]

/-- The cell vector is right invariant under the level. -/
theorem kpKubotaTestVector_mul_right
    (hconj : ∀ (t : T) (u : N), (t : G)⁻¹ * u * t ∈ N)
    (hW : ∀ k ∈ L, w * k * w⁻¹ ∈ L)
    (hχ : ∀ (t : T) (u : N), (t : G) * u ∈ L → χ t = 1)
    (g : G) (l : L) :
    kpKubotaTestVector T N L w χ (g * l) = kpKubotaTestVector T N L w χ g := by
  by_cases hg : ∃ t : T, ∃ u : N, ∃ k : L, g = (t : G) * u * w * k
  · obtain ⟨t, u, k, rfl⟩ := hg
    rw [mul_assoc ((t : G) * u * w), ← Subgroup.coe_mul,
      kpKubotaTestVector_apply hconj hW hχ, kpKubotaTestVector_apply hconj hW hχ]
  · have hg' : ¬∃ t : T, ∃ u : N, ∃ k : L, g * l = (t : G) * u * w * k := by
      rintro ⟨t, u, k, he⟩
      refine hg ⟨t, u, k * l⁻¹, ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, ← he, mul_inv_cancel_right]
    simp only [kpKubotaTestVector, dite_eq_right hg, dite_eq_right hg']

end Cell

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {S : Finset (FinitePlace K)}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (L : KPRankTwoWhittakerLevels D S)

local notation "F[" v "]" => placeCompletion K (Sum.inl v)
local notation "O[" v "]" => kpNumberFieldIntegralRings (K := K) (Sum.inl v)
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D (Sum.inl v))
local notation "q[" v "]" => projection (D.localCocycle (Sum.inl v))

omit [NeZero n] in
/-- If a torus element times an upper root element lies in the Kubota level,
then its torus factor lies there. -/
theorem kubota_torus_mem_of_mul_upper
    (upper : ∀ v : FinitePlace K, Multiplicative (F[v]) →* E[v])
    (weyl : ∀ v : FinitePlace K, E[v])
    (hu : ∀ v x, q[v] (upper v x) = transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
    (hKubota : IsKPRankTwoKubotaLevel D L upper weyl)
    (v : {v : FinitePlace K // v ∈ S})
    (hunit : ∀ z ∈ L.idealAt v, IsUnit (1 + z))
    {a : E[v.val]} {t : Fin 2 → (F[v.val])ˣ} (ht : q[v.val] a = diagonalMatrixUnits _ t)
    (x : F[v.val]) (hk : a * upper v.val (Multiplicative.ofAdd x) ∈ (L.splitAt v).range) :
    a ∈ (L.splitAt v).range := by
  obtain ⟨g, hg⟩ := hk
  have hp := congrArg q[v.val] hg
  rw [L.projection_splitAt, map_mul, ht, hu, toAdd_ofAdd] at hp
  obtain ⟨M, hM, hI⟩ := principalCongruence_entries g.property
  have hentry (i j : Fin 2) : (M i j : F[v.val]) =
      (t i : F[v.val]) * (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) (F[v.val])) i j := by
    rw [← hM, hp, Units.val_mul, diagonalMatrixUnits_val, coe_upper, Matrix.diagonal_mul]
  have h00 : (M 0 0 : F[v.val]) = t 0 := by
    simpa [Matrix.cons_val'] using hentry 0 0
  have h01 : (M 0 1 : F[v.val]) = (t 0 : F[v.val]) * x := by
    simpa [Matrix.cons_val'] using hentry 0 1
  have h00I : M 0 0 - 1 ∈ L.idealAt v := by simpa only [Matrix.one_apply_eq] using hI 0 0
  have h01I : M 0 1 ∈ L.idealAt v := by simpa using hI 0 1
  have ha : IsUnit (M 0 0) := by simpa using hunit _ h00I
  let b := ha.unit
  let z : O[v.val] := (b⁻¹ : (O[v.val])ˣ) * M 0 1
  have hz : z ∈ L.idealAt v := Ideal.mul_mem_left _ _ h01I
  have hb : (↑(b : O[v.val]) : F[v.val]) = t 0 :=
    (congrArg (fun r : O[v.val] => (r : F[v.val])) ha.unit_spec).trans h00
  have hzval : (z : F[v.val]) = x := by
    change (↑((b⁻¹ : (O[v.val])ˣ) : O[v.val]) : F[v.val]) * (M 0 1 : F[v.val]) = x
    rw [h01, ← hb, ← mul_assoc, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, one_mul]
  have hx : upper v.val (Multiplicative.ofAdd x) ∈ (L.splitAt v).range := by
    rw [← hzval]
    exact ((hKubota v).1 z hz).1
  have hk : a * upper v.val (Multiplicative.ofAdd x) ∈ (L.splitAt v).range := ⟨g, hg⟩
  simpa only [mul_inv_cancel_right] using mul_mem hk (inv_mem hx)

omit [NeZero n] in
private theorem diagonal_mem_integral_of_mem_split
    (v : {v : FinitePlace K // v ∈ S}) {a : E[v.val]} (ha : a ∈ (L.splitAt v).range)
    {t : Fin 2 → (F[v.val])ˣ} (ht : q[v.val] a = diagonalMatrixUnits _ t) (i : Fin 2) :
    (t i : F[v.val]) ∈ O[v.val] := by
  obtain ⟨g, rfl⟩ := ha
  rw [L.projection_splitAt] at ht
  obtain ⟨M, hM, _⟩ := principalCongruence_entries g.property
  have he := hM i i
  rw [ht, diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at he
  exact he.symm ▸ (M i i).property

open scoped Classical in
set_option maxHeartbeats 600000 in
private theorem borelHalfModulus_localEmbedding_eq_one_of_mem_split
    (v : {v : FinitePlace K // v ∈ S})
    {a : E[v.val]} (ha : a ∈ (L.splitAt v).range)
    {t : Fin 2 → (F[v.val])ˣ} (ht : q[v.val] a = diagonalMatrixUnits _ t)
    (hB : D.localEmbedding (.inl v.val) a ∈ borelPreimage (kpNumberFieldAdelicProjection D)) :
    (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨_, hB⟩ : ℂ) = 1 := by
  have hti : q[v.val] a⁻¹ = diagonalMatrixUnits _ t⁻¹ := by rw [map_inv, ht, map_inv]
  have htunit (i : Fin 2) : t i ∈ (O[v.val]).toSubmonoid.units :=
    ⟨diagonal_mem_integral_of_mem_split D L v ha ht i,
      diagonal_mem_integral_of_mem_split D L v (inv_mem ha) hti i⟩
  have hnorm (i : Fin 2) :
      ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion (.inl v.val) (t i)) : ℝ≥0) : ℝ) = 1 := by
    rw [kpPlaceIdeleInclusion_inl, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion]
    exact ((finitePlaceCompletionRingHom_isometry v.val).norm_map_of_map_zero (map_zero _) _).trans
      (norm_eq_one_of_mem_units (htunit i))
  have hdiag : (a.right : Matrix (Fin 2) (Fin 2) (F[v.val])) =
      Matrix.diagonal (fun i => (t i : F[v.val])) := congrArg Units.val ht
  have hproj := kpNumberFieldAdelicProjection_localEmbedding_of_diagonal D (.inl v.val) a t hdiag
  exact (borelHalfModulus_of_map_eq_diagonal hB hproj).trans (by
    simp only [hnorm, Real.one_rpow, Finset.prod_const_one, Complex.ofReal_one])

set_option maxHeartbeats 800000 in
/-- The normalized torus character at a place of `S` is trivial on its
intersection with the Kubota level. -/
theorem weight_eq_one_of_mem_kubota
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
    (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    (v : {v : FinitePlace K // v ∈ S}) {a : E[v.val]} (ha : a ∈ (L.splitAt v).range)
    (hT : a ∈ kpRankTwoWhittakerLocalTorus D S (.inl v.val)) :
    kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v.val) a = 1 := by
  classical
  obtain ⟨t, _, ht⟩ := (mem_localTorus_iff D S (.inl v.val) a).mp hT
  let T := kpRankTwoWhittakerLocalTorus D S
  let e := kpLocalSubgroupEmbedding D T (.inl v.val) ⟨a, hT⟩
  have haL : a ∈ KPRankTwoWhittakerLevels.localLevel D L v.val := by
    rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_left v.property]
    exact ha
  have he : (e : D.cocycle.Extension) =
      (letI := Classical.decEq (KTheory.NumberFieldPlace K); D.localEmbedding (.inl v.val) a) :=
    localEmbedding_decEq D _ _ _ a
  have heT : (letI := Classical.decEq (KTheory.NumberFieldPlace K); D.localEmbedding (.inl v.val) a) ∈
      kpRankTwoWhittakerAdelicTorus D S := he ▸ e.property
  have heT' : e = (⟨_, heT⟩ : kpRankTwoWhittakerAdelicTorus D S) := Subtype.ext he
  have hω : ωStar e = 1 :=
    (congrArg ωStar heT').trans (hL v.val ⟨a, haL⟩ heT)
  have he' : (e : D.cocycle.Extension) = D.localEmbedding (.inl v.val) a :=
    localEmbedding_decEq D _ _ _ a
  let eB : borelPreimage (kpNumberFieldAdelicProjection D) := ⟨e, hB e.property⟩
  have hmod : (borelHalfModulus (kpNumberFieldAdelicProjection D) eB : ℂ) = 1 := by
    have hB' : D.localEmbedding (.inl v.val) a ∈
        borelPreimage (kpNumberFieldAdelicProjection D) := he' ▸ hB e.property
    have heB : eB = (⟨_, hB'⟩ : borelPreimage (kpNumberFieldAdelicProjection D)) :=
      Subtype.ext he'
    exact (congrArg (fun z => (borelHalfModulus (kpNumberFieldAdelicProjection D) z : ℂ))
      heB).trans (borelHalfModulus_localEmbedding_eq_one_of_mem_split D L v ha ht hB')
  have hωval : (ωStar e : ℂ) = 1 := congrArg (fun z : ℂˣ => (z : ℂ)) hω
  calc
    _ = (ωStar e : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D) eB : ℂ) :=
      weight_of_mem' D S hB ωStar hT
    _ = 1 * 1 := congrArg₂ (· * ·) hωval hmod
    _ = 1 := one_mul 1

/-- The local ideals in the inducing data consist of elements of positive
valuation, so their principal translates are integral units. -/
theorem _root_.Langlands.KazhdanPatterson.KPRankTwoGaussWhittakerInduction.isUnit_one_add
    {hζ : (primitiveRoots n K).Nonempty} {C : KPRankTwoAdelicCoverData hζ}
    {ψ : AddChar (Adeles K) Circle} {X : K} {ε : rootsOfUnity n K →* ℂˣ}
    {upper : ∀ v : FinitePlace K, Multiplicative (F[v]) →*
      (C.datum.localCocycle (.inl v)).Extension}
    {weyl : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension}
    {χ : HeckeCharacter K} {σ : ℝ} (I : KPRankTwoGaussWhittakerInduction C S ψ X ε upper weyl χ σ)
    (v : {v : FinitePlace K // v ∈ S}) (x : O[v.val]) (hx : x ∈ I.levels.idealAt v) :
    IsUnit (1 + x) := by
  have h := one_le_idealOrder I.levelIdeal_ne_bot ((I.mem_iff_levelIdeal_le v.val).mp v.property)
  have hl := mem_idealAt_iff_lattice I.levelIdeal_ne_bot v.val _ (I.mem_idealAt_iff v)
  exact isUnit_one_add_of_lattice v.val x (by exact_mod_cast h) ((hl _).mp ⟨x, hx, rfl⟩)

set_option maxHeartbeats 600000 in
/-- At places in `S` the weighted Kubota cell provides the normalized finite
test section and its torus, unipotent and level transformation laws. -/
theorem exists_kpKubotaTestSection
    (upper : ∀ v : FinitePlace K, Multiplicative (F[v]) →* E[v])
    (weyl : ∀ v : FinitePlace K, E[v])
    (hu : ∀ v x, q[v] (upper v x) = transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
    (hw : ∀ v, q[v] (weyl v) = GeneralLinear.permutation 2 (F[v]) Fin.revPerm)
    (hKubota : IsKPRankTwoKubotaLevel D L upper weyl)
    (v : {v : FinitePlace K // v ∈ S})
    (hunit : ∀ z ∈ L.idealAt v, IsUnit (1 + z))
    (hpow : ∀ z ∈ L.idealAt v, ∃ a : F[v.val], a ^ n = 1 + (z : F[v.val]))
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
    (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar) :
    ∃ f : E[v.val] → ℂ,
      IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D L v.val) f ∧
      f (weyl v.val) = 1 ∧
      (∀ g ∈ Function.support f,
        ∃ t ∈ kpRankTwoWhittakerLocalTorus D S (.inl v.val),
          ∃ x : Multiplicative (F[v.val]),
            ∃ k ∈ KPRankTwoWhittakerLevels.localLevel D L v.val,
              g = t * upper v.val x * k * weyl v.val) ∧
      (∀ t g : E[v.val], t ∈ kpRankTwoWhittakerLocalTorus D S (.inl v.val) →
        f (t * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v.val) t * f g) ∧
      ∀ x g, f (upper v.val x * g) = f g := by
  classical
  let H := kpRankTwoWhittakerLocalTorus D S (.inl v.val)
  let N := (upper v.val).range
  let J := (L.splitAt v).range
  let w := weyl v.val
  let ν := kpLocalSphericalCharacter D (kpRankTwoWhittakerLocalTorus D S) hB ωStar (.inl v.val)
  have hJ : KPRankTwoWhittakerLevels.localLevel D L v.val = J := by
    rw [KPRankTwoWhittakerLevels.localLevel, dite_eq_left v.property]
  have hconj (t : H) (u : N) : (t : E[v.val])⁻¹ * u * t ∈ N := by
    obtain ⟨a, _, ht⟩ := (mem_localTorus_iff D S (.inl v.val) t).mp t.property
    have ht' : q[v.val] (t : E[v.val])⁻¹ = diagonalMatrixUnits _ a⁻¹ := by
      rw [map_inv, ht, map_inv]
    obtain ⟨x, hx⟩ := u.property
    have h := conj_upper (D.localCocycle (.inl v.val)) n (degree_ne_zero (.inl v.val))
      coefficient_pow (upper v.val) (hu v.val) ht' (Multiplicative.toAdd x)
    exact ⟨_, by simpa only [ofAdd_toAdd, hx, inv_inv] using h.symm⟩
  have hW (k : E[v.val]) (hk : k ∈ J) : w * k * w⁻¹ ∈ J :=
    kubota_conj_weyl_mem D L upper weyl hu hw hKubota v hunit hpow hk
  have hχ (t : H) (u : N) (htu : (t : E[v.val]) * u ∈ J) : ν t = 1 := by
    obtain ⟨a, _, ht⟩ := (mem_localTorus_iff D S (.inl v.val) t).mp t.property
    obtain ⟨x, hx⟩ := u.property
    have htu' : (t : E[v.val]) * upper v.val (Multiplicative.ofAdd (Multiplicative.toAdd x)) ∈ J := by
      rwa [ofAdd_toAdd, hx]
    have htJ := kubota_torus_mem_of_mul_upper D L upper weyl hu hKubota v hunit ht _ htu'
    apply Units.ext
    rw [Units.val_one, ← weight_of_mem D S hB ωStar t.property]
    exact weight_eq_one_of_mem_kubota D L hB ωStar hL v htJ t.property
  refine ⟨kpKubotaTestVector H N J w ν, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ]
    intro k hk g
    exact kpKubotaTestVector_mul_right hconj hW hχ g ⟨k, hk⟩
  · simpa only [Subgroup.coe_one, one_mul, mul_one, map_one, Units.val_one] using
      kpKubotaTestVector_apply hconj hW hχ 1 1 1
  · intro g hg
    by_cases hs : ∃ t : H, ∃ u : N, ∃ k : J, g = (t : E[v.val]) * u * w * k
    · obtain ⟨t, u, k, he⟩ := hs
      obtain ⟨x, hx⟩ := u.property
      refine ⟨t, t.property, x, w * (k : E[v.val]) * w⁻¹, hJ.symm ▸ hW k k.property, ?_⟩
      rw [he, hx]
      change (t : E[v.val]) * u * w * k = t * u * (w * (k : E[v.val]) * w⁻¹) * w
      group
    · exact (hg (by simp only [kpKubotaTestVector, dite_eq_right hs])).elim
  · intro t g ht
    rw [weight_of_mem D S hB ωStar ht]
    simpa only [Subgroup.coe_one, Subgroup.coe_mk, mul_one] using
      kpKubotaTestVector_mul hconj hW hχ ⟨t, ht⟩ 1 g
  · intro x g
    simpa only [Subgroup.coe_one, Subgroup.coe_mk, one_mul, map_one, Units.val_one] using
      kpKubotaTestVector_mul hconj hW hχ 1 ⟨upper v.val x, ⟨x, rfl⟩⟩ g

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
