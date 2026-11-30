import Langlands.GroupScheme.VectorBilinearCoordinateGroup

/-! # Quadratic coordinate changes of vector bilinear coordinate groups

A map `(a, b) ↦ (M a, N b + q(a))`, with `M`, `N` matrices and `q` a vector-valued quadratic
form, is a homomorphism between vector bilinear coordinate groups when the cocycles are related
by `N β(a, a') + q(a + a') - q(a) - q(a') = β'(M a, M a')`, an identity of coefficients
(`IsQuadCompatible`). This module records the homomorphism on coordinates over every
commutative ring.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial

namespace Langlands.GroupScheme.VectorBilinearCoordinate

section Change

variable {S : Type w} [CommRing S] {ι ι' κ κ' : Type v} [Fintype ι] [Fintype ι'] [Fintype κ]

/-- The linear map `a ↦ (∑ᵢ aᵢ Mᵢₖ)ₖ`. -/
def matrixVec (M : ι → ι' → S) (a : ι → S) : ι' → S := fun k => ∑ i, a i * M i k

omit [Fintype ι'] in
theorem matrixVec_add (M : ι → ι' → S) (a a' : ι → S) :
    matrixVec M (a + a') = matrixVec M a + matrixVec M a' := by
  funext k
  simp only [matrixVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [Fintype ι'] in
@[simp] theorem matrixVec_zero (M : ι → ι' → S) : matrixVec M 0 = 0 := by
  funext k
  simp [matrixVec]

/-- The quadratic form `q(a) = β_q(a, a)`. -/
def quad (q : ι → ι → κ' → S) (a : ι → S) : κ' → S := form q a a

/-- The compatibility of a quadratic coordinate change `(M, N, q)` with cocycles `c` and `d`:
`∑ₖₖ' Mᵢₖ Mⱼₖ' dₖₖ'ₗ = ∑ₘ cᵢⱼₘ Nₘₗ + qᵢⱼₗ + qⱼᵢₗ`. -/
def IsQuadCompatible (c : ι → ι → κ → S) (d : ι' → ι' → κ' → S) (M : ι → ι' → S)
    (N : κ → κ' → S) (q : ι → ι → κ' → S) : Prop :=
  ∀ i j l, ∑ k, ∑ k', M i k * M j k' * d k k' l = ∑ m, c i j m * N m l + q i j l + q j i l

theorem form_matrixVec_of_isQuadCompatible {c : ι → ι → κ → S} {d : ι' → ι' → κ' → S}
    {M : ι → ι' → S} {N : κ → κ' → S} {q : ι → ι → κ' → S}
    (h : IsQuadCompatible c d M N q) (a a' : ι → S) :
    form d (matrixVec M a) (matrixVec M a') =
      matrixVec N (form c a a') + form q a a' + form q a' a := by
  funext l
  have lhs : form d (matrixVec M a) (matrixVec M a') l =
      ∑ i, ∑ j, (∑ k, ∑ k', M i k * M j k' * d k k' l) * (a i * a' j) := by
    calc form d (matrixVec M a) (matrixVec M a') l
        = ∑ k, ∑ k', ∑ i, ∑ j, d k k' l * (a i * M i k) * (a' j * M j k') := by
          simp only [form, matrixVec, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ k', ∑ j, d k k' l * (a i * M i k) * (a' j * M j k') :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ k', ∑ j, d k k' l * (a i * M i k) * (a' j * M j k') := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ k', d k k' l * (a i * M i k) * (a' j * M j k') :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ k', d k k' l * (a i * M i k) * (a' j * M j k') :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, (∑ k, ∑ k', M i k * M j k' * d k k' l) * (a i * a' j) := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
          ring
  have r1 : matrixVec N (form c a a') l = ∑ i, ∑ j, (∑ m, c i j m * N m l) * (a i * a' j) := by
    simp only [matrixVec, form, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have r2 : form q a a' l = ∑ i, ∑ j, q i j l * (a i * a' j) := by
    simp only [form]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have r3 : form q a' a l = ∑ i, ∑ j, q j i l * (a i * a' j) := by
    simp only [form]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Pi.add_apply, Pi.add_apply, lhs, r1, r2, r3, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h i j l]
  ring

namespace Coordinates

variable {c : ι → ι → κ → S} {d : ι' → ι' → κ' → S}

/-- The quadratic coordinate change `(a, b) ↦ (M a, N b + q(a))` as a homomorphism of vector
bilinear coordinate groups. -/
def quadMap (M : ι → ι' → S) (N : κ → κ' → S) (q : ι → ι → κ' → S)
    (h : IsQuadCompatible c d M N q) : Coordinates c →* Coordinates d where
  toFun x := ⟨matrixVec M x.vec, matrixVec N x.center + quad q x.vec⟩
  map_one' := by
    ext l
    · simp
    · simp [quad]
  map_mul' x y := by
    ext l
    · simp [matrixVec_add]
    · change (matrixVec N (x.center + y.center + form c x.vec y.vec) + quad q (x.vec + y.vec)) l =
        (matrixVec N x.center + quad q x.vec + (matrixVec N y.center + quad q y.vec) +
          form d (matrixVec M x.vec) (matrixVec M y.vec)) l
      rw [matrixVec_add, matrixVec_add, form_matrixVec_of_isQuadCompatible h]
      simp only [quad, form_add_left, form_add_right, Pi.add_apply]
      ring

@[simp] theorem vec_quadMap (M : ι → ι' → S) (N : κ → κ' → S) (q : ι → ι → κ' → S)
    (h : IsQuadCompatible c d M N q) (x : Coordinates c) :
    (quadMap M N q h x).vec = matrixVec M x.vec := rfl

@[simp] theorem center_quadMap (M : ι → ι' → S) (N : κ → κ' → S) (q : ι → ι → κ' → S)
    (h : IsQuadCompatible c d M N q) (x : Coordinates c) :
    (quadMap M N q h x).center = matrixVec N x.center + quad q x.vec := rfl

end Coordinates

omit [Fintype ι] in
theorem IsQuadCompatible.map {T : Type*} [CommRing T] {c : ι → ι → κ → S}
    {d : ι' → ι' → κ' → S} {M : ι → ι' → S} {N : κ → κ' → S} {q : ι → ι → κ' → S}
    (h : IsQuadCompatible c d M N q) (f : S →+* T) :
    IsQuadCompatible (fun i j k => f (c i j k)) (fun k k' l => f (d k k' l))
      (fun i k => f (M i k)) (fun k l => f (N k l)) (fun i j l => f (q i j l)) := by
  intro i j l
  have := congrArg f (h i j l)
  simpa [map_sum, map_mul, map_add] using this

end Change

section Bijective

variable {S : Type w} [CommRing S] {ι κ : Type v} [Fintype ι] [Fintype κ]

/-- A quadratic coordinate change between coordinates indexed by the same types is bijective
when its two matrices have one-sided inverses on both sides. -/
theorem Coordinates.quadMap_bijective {c d : ι → ι → κ → S} {M M' : ι → ι → S}
    {N N' : κ → κ → S} {q : ι → ι → κ → S} (h : IsQuadCompatible c d M N q)
    (hM : ∀ a, matrixVec M' (matrixVec M a) = a) (hM' : ∀ a, matrixVec M (matrixVec M' a) = a)
    (hN : ∀ b, matrixVec N' (matrixVec N b) = b) (hN' : ∀ b, matrixVec N (matrixVec N' b) = b) :
    Function.Bijective (Coordinates.quadMap M N q h) := by
  constructor
  · intro x y hxy
    have hv : x.vec = y.vec := by
      have := congrArg (fun z => matrixVec M' z.vec) hxy
      simpa only [Coordinates.vec_quadMap, hM] using this
    have hc := congrArg (fun z => matrixVec N' (z.center - quad q x.vec)) hxy
    simp only [Coordinates.center_quadMap, hv, add_sub_cancel_right, hN] at hc
    exact Coordinates.ext hv hc
  · intro z
    refine ⟨⟨matrixVec M' z.vec, matrixVec N' (z.center - quad q (matrixVec M' z.vec))⟩, ?_⟩
    ext l
    · simp only [Coordinates.vec_quadMap, hM']
    · simp only [Coordinates.center_quadMap, hN', sub_add_cancel]

end Bijective

section MapNaturality

variable {S : Type w} [CommRing S] {S₂ : Type*} [CommRing S₂] {ι ι' κ κ' : Type v}
  [Fintype ι] [Fintype ι'] [Fintype κ]

/-- Quadratic coordinate changes commute with ring maps applied to all their data. -/
theorem Coordinates.quadMap_map (ψ : S →+* S₂) {c : ι → ι → κ → S} {d : ι' → ι' → κ' → S}
    {M : ι → ι' → S} {N : κ → κ' → S} {q : ι → ι → κ' → S} (h : IsQuadCompatible c d M N q)
    {c₂ : ι → ι → κ → S₂} {d₂ : ι' → ι' → κ' → S₂} {M₂ : ι → ι' → S₂} {N₂ : κ → κ' → S₂}
    {q₂ : ι → ι → κ' → S₂} (h₂ : IsQuadCompatible c₂ d₂ M₂ N₂ q₂)
    (hc : ∀ i j k, ψ (c i j k) = c₂ i j k) (hd : ∀ i j k, ψ (d i j k) = d₂ i j k)
    (hM : ∀ i k, ψ (M i k) = M₂ i k) (hN : ∀ k l, ψ (N k l) = N₂ k l)
    (hq : ∀ i j l, ψ (q i j l) = q₂ i j l) (x : Coordinates c) :
    Coordinates.map ψ hd (Coordinates.quadMap M N q h x) =
      Coordinates.quadMap M₂ N₂ q₂ h₂ (Coordinates.map ψ hc x) := by
  ext l
  · simp [matrixVec, map_sum, map_mul, hM]
  · simp [matrixVec, quad, form, map_sum, map_mul, map_add, hN, hq]

end MapNaturality

end Langlands.GroupScheme.VectorBilinearCoordinate
