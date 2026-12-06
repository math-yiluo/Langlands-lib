import Langlands.Shimura.Unitary.SignatureUnitaryTorusCharacters

/-!
# The real Weyl group of the determinant-one signature group
-/

noncomputable section

namespace Langlands.Shimura

variable {n r : ℕ}

local notation "U" => signatureUnitary n r
local notation "S" => signatureDetOne n r
local notation "T" => signatureDiagonalTorus n r
local notation "T₁" => signatureDetOneTorus n r
local notation "N" => Subgroup.normalizer (T : Set U)
local notation "N₁" => Subgroup.normalizer (T₁ : Set S)

private theorem scalar_mem_diagonalTorus (z : Circle) : signatureCircleScalar n r z ∈ T := by
  rw [← signatureCircleDiagonal_range r, ← signatureCircleDiagonal_const r z]
  exact ⟨fun _ => z, rfl⟩

/-- In the determinant-one group, normalizing its diagonal torus is equivalent to
normalizing the full unitary diagonal torus. -/
theorem signatureDetOne_mem_normalizer_iff (hn : 0 < n) (s : S) :
    s ∈ N₁ ↔ s.val ∈ N := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hs g
    obtain ⟨⟨z, t⟩, ht⟩ := signatureUnitaryCentralCover_surjective n r hn g
    change signatureCircleScalar n r z * t.val = g at ht
    subst g
    let c := signatureCircleScalar n r z
    have hc : c ∈ T := scalar_mem_diagonalTorus z
    have hcs : Commute c s.val := signatureCircleScalar_commute n r z s.val
    have hmem (u : U) : c * u ∈ T ↔ u ∈ T :=
      ⟨fun hu => by simpa only [inv_mul_cancel_left] using mul_mem (inv_mem hc) hu,
        mul_mem hc⟩
    have hconj : s.val * (c * t.val) * s.val⁻¹ = c * (s.val * t.val * s.val⁻¹) := by
      calc
        _ = (s.val * c) * t.val * s.val⁻¹ := by rw [mul_assoc s.val c]
        _ = _ := by
          rw [← hcs.eq]
          simp only [mul_assoc]
    rw [hconj, hmem, hmem]
    exact hs t
  · intro hs t
    exact hs t.val

/-- The determinant-one torus normalizer maps into the full unitary torus normalizer. -/
def signatureDetOneNormalizerInclusion (hn : 0 < n) : N₁ →* N where
  toFun s := ⟨s.val.val, (signatureDetOne_mem_normalizer_iff hn s.val).mp s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The determinant-one torus normalizer acts by permuting coordinate lines. -/
def signatureDetOneNormalizerPermutation (hn : 0 < n) : N₁ →* Equiv.Perm (Fin n) :=
  (signatureNormalizerPermutation n r).comp (signatureDetOneNormalizerInclusion hn)

/-- Every real Weyl element has a determinant-one representative. -/
theorem signatureDetOneNormalizerPermutation_range (hn : 0 < n) :
    (signatureDetOneNormalizerPermutation (r := r) hn).range =
      (signatureNormalizerPermutation n r).range := by
  ext w
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨signatureDetOneNormalizerInclusion hn s, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨⟨z, s⟩, hs⟩ := signatureUnitaryCentralCover_surjective n r hn g.val
    change signatureCircleScalar n r z * s.val = g.val at hs
    let c : N := ⟨signatureCircleScalar n r z, Subgroup.le_normalizer (scalar_mem_diagonalTorus z)⟩
    have hsN : s.val ∈ N := by
      have h := mul_mem (inv_mem c.property) g.property
      change (signatureCircleScalar n r z)⁻¹ * g.val ∈ N at h
      rwa [← hs, inv_mul_cancel_left] at h
    let s' : N₁ := ⟨s, (signatureDetOne_mem_normalizer_iff hn s).mpr hsN⟩
    have hg : c * signatureDetOneNormalizerInclusion hn s' = g := Subtype.ext hs
    have hc : signatureNormalizerPermutation n r c = 1 := by
      rw [← MonoidHom.mem_ker, signatureNormalizerPermutation_ker]
      exact scalar_mem_diagonalTorus z
    refine ⟨s', ?_⟩
    change signatureNormalizerPermutation n r (signatureDetOneNormalizerInclusion hn s') =
      signatureNormalizerPermutation n r g
    rw [← hg, map_mul, hc, one_mul]

/-- The determinant-one diagonal torus is the kernel of the coordinate-line action. -/
theorem signatureDetOneNormalizerPermutation_ker (hn : 0 < n) :
    (signatureDetOneNormalizerPermutation (r := r) hn).ker = (T₁).subgroupOf N₁ := by
  ext s
  change signatureDetOneNormalizerInclusion hn s ∈ (signatureNormalizerPermutation n r).ker ↔
    s.val ∈ T₁
  rw [signatureNormalizerPermutation_ker]
  rfl

/-- The real Weyl group of the determinant-one diagonal torus is the group of
signature-preserving permutations. -/
def signatureDetOneDiagonalWeylEquiv (hn : 0 < n) :
    (N₁ ⧸ (T₁).subgroupOf N₁) ≃* (signatureNormalizerPermutation n r).range :=
  (QuotientGroup.quotientMulEquivOfEq (signatureDetOneNormalizerPermutation_ker hn).symm).trans
    ((QuotientGroup.quotientKerEquivRange (signatureDetOneNormalizerPermutation hn)).trans
      (MulEquiv.subgroupCongr (signatureDetOneNormalizerPermutation_range hn)))

end Langlands.Shimura
