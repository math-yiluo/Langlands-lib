import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetAveraging
import Langlands.Global.AdelicBlockCompactProjection

/-! # Compact parabolic elements and covariance of compact Levi averaging

Compact parabolic elements are block diagonal at the archimedean places. Haar averaging
then gives covariance with respect to their archimedean Levi parts. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open scoped Classical

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField AdelicBlockParabolic AdelicBlockDeterminantCharacter
  PrimitiveAdelicHeight

section Blocks

variable {n : ℕ} (B : GeneralLinear.BlockShape n)

/-- A parabolic matrix that also lies in the opposite parabolic is block diagonal. -/
theorem eq_leviEmbedding_of_mem_opposite {R : Type*} [CommRing R]
    (g : B.parabolic R) (hg : g.val ∈ B.oppositeParabolic R) :
    g.val = B.leviEmbedding R (B.leviProjection R g) := by
  apply Units.ext
  apply Matrix.ext
  intro x y
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
  change g.val (B.index i a) (B.index j b) = B.leviEmbedding R (B.leviProjection R g)
    (B.index i a) (B.index j b)
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [(B.mem_oppositeParabolic_iff _ _).mp hg i j a b hij,
      B.leviEmbedding_apply_ne R _ a b hij.ne]
  · rw [GeneralLinear.BlockShape.leviEmbedding_apply_same,
      GeneralLinear.BlockShape.leviProjection_apply]
  · rw [(B.mem_parabolic_iff _ _).mp g.property i j a b hij,
      B.leviEmbedding_apply_ne R _ a b hij.ne']

/-- A unitary matrix whose blocks strictly below the diagonal vanish also has vanishing blocks
strictly above the diagonal. -/
theorem unitary_upper_zero {A : Type*} [CommRing A] [StarRing A]
    (U : Matrix (Fin n) (Fin n) A) (hU : U ∈ Matrix.unitaryGroup (Fin n) A)
    (hlow : ∀ (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)),
      j < i → U (B.index i a) (B.index j b) = 0)
    (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)) (hij : i < j) :
    U (B.index i a) (B.index j b) = 0 := by
  have hblk : U.BlockTriangular B.coordinateBlock := by
    intro x y hxy
    obtain ⟨⟨i', a'⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j', b'⟩, rfl⟩ := B.indexEquiv.surjective y
    have hx : B.coordinateBlock (B.indexEquiv ⟨i', a'⟩) = i' := by
      simp [GeneralLinear.BlockShape.coordinateBlock]
    have hy : B.coordinateBlock (B.indexEquiv ⟨j', b'⟩) = j' := by
      simp [GeneralLinear.BlockShape.coordinateBlock]
    rw [hx, hy] at hxy
    exact hlow i' j' a' b' hxy
  have hstar : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  haveI : Invertible U := invertibleOfLeftInverse U (star U) hstar
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hstar
  have hblk' : (star U).BlockTriangular B.coordinateBlock := by
    rw [← hinv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hblk
  have hb : B.coordinateBlock (B.index i a) < B.coordinateBlock (B.index j b) := by
    simpa [GeneralLinear.BlockShape.coordinateBlock, GeneralLinear.BlockShape.index] using hij
  have h := hblk' hb
  rw [Matrix.star_apply] at h
  exact star_eq_zero.mp h

end Blocks

section Archimedean

variable {F : Type u} [Field F] [NumberField F]

omit [NumberField F] in
/-- An archimedean matrix that is both orthogonal/unitary and upper block triangular lies in the
opposite parabolic. -/
theorem mem_oppositeParabolic_of_compact {n : ℕ} (B : GeneralLinear.BlockShape n)
    (g : InfiniteAdelicGL F n) (hK : g ∈ standardInfiniteCompact F n)
    (hP : g ∈ B.parabolic (InfiniteAdeleRing F)) :
    g ∈ B.oppositeParabolic (InfiniteAdeleRing F) := by
  obtain ⟨hR, hC⟩ := (mem_standardInfiniteCompact_iff F n g).mp hK
  have hzero : ∀ (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)), j < i →
      archimedeanGLCoordinates F n g (B.index i a) (B.index j b) = 0 := by
    intro i j a b hij
    rw [archimedeanGLCoordinates_apply, (B.mem_parabolic_iff _ _).mp hP i j a b hij, map_zero]
  apply (B.mem_oppositeParabolic_iff _ _).mpr
  intro i j a b hij
  apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
  rw [map_zero, ← archimedeanGLCoordinates_apply]
  apply Prod.ext
  · funext v
    exact unitary_upper_zero B (ArchimedeanGL.realMatrix F n (archimedeanGLCoordinates F n g) v)
      (hR v) (fun i' j' a' b' h => congrArg (fun z => z.1 v) (hzero i' j' a' b' h)) i j a b hij
  · funext v
    exact unitary_upper_zero B
      (ArchimedeanGL.complexMatrix F n (archimedeanGLCoordinates F n g) v)
      (hC v) (fun i' j' a' b' h => congrArg (fun z => z.2 v) (hzero i' j' a' b' h)) i j a b hij

variable {r t : ℕ}

/-- The archimedean Levi part of a compact parabolic element, in `K_(M,∞)`. -/
def compactLeviPart (p : Full F (blockShape r t)) (hp : p.val ∈ standardCompact F (r + t + 2)) :
    compactLevi F r t :=
  ⟨leviInfinite F (blockShape r t) ((blockShape r t).leviProjection (Adeles F) p), fun i => by
    have hInf := ((mem_standardCompact_iff F (r + t + 2) _).mp hp).1
    have h := leviProjection_mem_standardInfiniteCompact (blockShape r t) F
      (infinite F (blockShape r t) p) hInf i
    rwa [leviProjection_infinite] at h⟩

/-- At the archimedean places a compact parabolic element is the block-diagonal matrix of its
Levi part. -/
theorem infinite_eq_leviEmbedding (p : Full F (blockShape r t))
    (hp : p.val ∈ standardCompact F (r + t + 2)) :
    AdelicGL.infinite F (r + t + 2) p.val =
      (blockShape r t).leviEmbedding (InfiniteAdeleRing F) (compactLeviPart p hp).val := by
  have hInf := ((mem_standardCompact_iff F (r + t + 2) _).mp hp).1
  have h := eq_leviEmbedding_of_mem_opposite (blockShape r t) (infinite F (blockShape r t) p)
    (mem_oppositeParabolic_of_compact (blockShape r t) _ hInf
      (infinite F (blockShape r t) p).property)
  rw [leviProjection_infinite] at h
  exact h

/-- Covariance of the compact datum under compact parabolic elements: only the archimedean
Levi part of the parabolic element enters. -/
theorem compactDatum_mul_infinite (a : InfiniteAdelicGL F (r + t + 2) → ℂ)
    (w : FullLevi F (blockShape r t) → ℂ)
    (p : Full F (blockShape r t)) (hp : p.val ∈ standardCompact F (r + t + 2))
    (k : standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    compactDatum a w (⟨p.val, hp⟩ * k) m =
      compactDatum a w k (m * AdelicBlockParabolic.leviPair F (blockShape r t)
        (compactLeviPart p hp).val 1) := by
  let q := compactLeviPart p hp
  let K := AdelicGL.infinite F (r + t + 2) k.val
  have hK : AdelicGL.infinite F (r + t + 2)
      (⟨p.val, hp⟩ * k : standardCompact F (r + t + 2)).val = compactLeviEmbedding q * K := by
    rw [Subgroup.coe_mul, map_mul, infinite_eq_leviEmbedding p hp]
    rfl
  let G : compactLevi F r t → ℂ := fun κ =>
    a (compactLeviEmbedding κ * K) *
      w (m * AdelicBlockParabolic.leviPair F (blockShape r t) q.val 1 *
        AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1)
  have hG (κ : compactLevi F r t) : G (κ * q) =
      a (compactLeviEmbedding κ * AdelicGL.infinite F (r + t + 2)
        (⟨p.val, hp⟩ * k : standardCompact F (r + t + 2)).val) *
        w (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) := by
    simp only [G]
    rw [hK, map_mul, mul_assoc]
    congr 2
    have h1 : AdelicBlockParabolic.leviPair F (blockShape r t) q.val 1 *
        AdelicBlockParabolic.leviPair F (blockShape r t) (κ * q).val⁻¹ 1 =
          AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1 := by
      funext i
      simp only [AdelicBlockParabolic.leviPair, Pi.mul_apply, Subgroup.coe_mul, mul_inv_rev,
        Pi.inv_apply, AdelicGL.pair_mul]
      rw [← mul_assoc, mul_inv_cancel, one_mul, Pi.one_apply, mul_one]
    rw [mul_assoc, h1]
  unfold compactDatum
  have h := integral_compactLeviHaar_mul_right F r t G q
  simp only [hG] at h
  exact h

end Archimedean

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
