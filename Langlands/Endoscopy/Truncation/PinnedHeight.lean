import Langlands.Endoscopy.Truncation.PinnedBlocks
import Langlands.Endoscopy.Truncation.PinnedReversal
import Langlands.Global.AdelicWeilPointTransport
import Langlands.Global.GeneralLinearStandardFamilyCompact
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.Global.ArthurTruncationCentralTranslation

/-! # The standard compact and the height of the pinned GL involution -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped Matrix CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear GroupScheme.RealTorusSpace
open Global Global.PrimitiveAdelicHeight Global.AdelicGroupPoints Global.GeneralLinearGroupPoints
open Global.AdelicBlockEisensteinGeometry Global.GeneralLinearStandardFamily
open Global.ArthurTruncation Global.ArthurParabolicSpaces Aubert.General.RationalPointFamily.GL

universe u

variable {n : ℕ}

private theorem signedReversal_unitary {𝕜 : Type*} [RCLike 𝕜]
    (X Y : Matrix (Fin n) (Fin n) 𝕜)
    (hY : ∀ i j, Y i j = (-1) ^ i.val * X j.rev i.rev * (-1) ^ j.val)
    (hX : X ∈ Matrix.unitaryGroup (Fin n) 𝕜) : Y ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  let D := Matrix.diagonal fun i : Fin n => (-1 : 𝕜) ^ i.val
  have hD : D ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have h (i : Fin n) : (-1 : 𝕜) ^ i.val * star ((-1 : 𝕜) ^ i.val) = 1 := by
      simp only [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    exact h i
  let e := Matrix.reindexRingEquiv 𝕜 (Fin.revPerm (n := n))
  have hR : e Xᵀ ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr hX)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change e Xᵀ * (Matrix.reindex Fin.revPerm Fin.revPerm Xᵀ)ᴴ = 1
    rw [Matrix.conjTranspose_reindex]
    change e Xᵀ * e (star Xᵀ) = 1
    rw [← map_mul, h, map_one]
  have hy : Y = D * e Xᵀ * D := by
    ext i j
    rw [hY, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [hy]
  exact mul_mem (mul_mem hD hR) hD

private theorem signedReversal_map_unitary {R 𝕜 : Type*} [CommRing R] [RCLike 𝕜]
    (φ : R →+* 𝕜) (X Y : Matrix (Fin n) (Fin n) R)
    (hY : ∀ i j, Y i j = (-1) ^ i.val * X j.rev i.rev * (-1) ^ j.val)
    (hX : φ.mapMatrix X ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    φ.mapMatrix Y ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  refine signedReversal_unitary _ _ (fun i j => ?_) hX
  change φ (Y i j) = (-1) ^ i.val * φ (X j.rev i.rev) * (-1) ^ j.val
  simp only [hY, map_mul, map_pow, map_neg, map_one]

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "iD" => diagonalTorus (Fin n) (CommRingCat.of F)
local notation "ν₀" => upperCocharacter F n

private local instance glAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance glFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- The matrix of the pinned automorphism on the full adele ring. -/
theorem adelicPointsIso_pinned (e : GLG ≅ GLG) (he : IsPinned e)
    (x : AdelicGroupPoints F GLG) (i j : Fin n) :
    (adelicEquiv F n (adelicPointsIso F e x)).val i j =
      (-1) ^ i.val * (adelicEquiv F n x⁻¹).val j.rev i.rev * (-1) ^ j.val := by
  rw [map_inv]
  exact he.affine (CommAlgCat.of F (Adeles F)) x i j

set_option maxHeartbeats 800000 in
/-- The pinned inverse transpose preserves the standard adelic compact. -/
theorem adelicPointsIso_pinned_mem_standardCompactPoints (e : GLG ≅ GLG) (he : IsPinned e)
    (x : AdelicGroupPoints F GLG) (hx : x ∈ standardCompactPoints F n) :
    adelicPointsIso F e x ∈ standardCompactPoints F n := by
  have hi : adelicEquiv F n x⁻¹ ∈ standardCompact F n :=
    (standardCompactPoints F n).inv_mem hx
  change adelicEquiv F n (adelicPointsIso F e x) ∈ standardCompact F n
  have hf (y : AdelicGroupPoints F GLG) (hy : y ∈ standardCompactPoints F n)
      (i j : Fin n) (v : Global.FinitePlace F) :
      AdelicGL.finite F n (adelicEquiv F n (adelicPointsIso F e y)) i j v ∈
        v.adicCompletionIntegers F := by
    have hyi : adelicEquiv F n y⁻¹ ∈ standardCompact F n :=
      (standardCompactPoints F n).inv_mem hy
    rw [mem_standardCompact_iff, FiniteAdelicGL.mem_standardIntegral] at hyi
    let φ : Adeles F →+* FiniteCompletion F v :=
      (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
    change φ ((adelicEquiv F n (adelicPointsIso F e y)).val i j) ∈ _
    rw [adelicPointsIso_pinned F n e he]
    simp only [map_mul, map_pow, map_neg, map_one]
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_) (pow_mem (neg_mem (one_mem _)) _)
    exact hyi.2.1 j.rev i.rev v
  rw [mem_standardCompact_iff, mem_standardInfiniteCompact_iff,
    FiniteAdelicGL.mem_standardIntegral] at hi ⊢
  refine ⟨⟨?_, ?_⟩, hf x hx, ?_⟩
  · intro v
    exact signedReversal_map_unitary (((realCoord v).comp
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom).comp
        (RingHom.fst _ (FiniteAdeleRing (𝓞 F) F)))
      (adelicEquiv F n x⁻¹).val (adelicEquiv F n (adelicPointsIso F e x)).val
      (adelicPointsIso_pinned F n e he x) (hi.1.1 v)
  · intro v
    exact signedReversal_map_unitary (((complexCoord v).comp
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom).comp
        (RingHom.fst _ (FiniteAdeleRing (𝓞 F) F)))
      (adelicEquiv F n x⁻¹).val (adelicEquiv F n (adelicPointsIso F e x)).val
      (adelicPointsIso_pinned F n e he x) (hi.1.2 v)
  · rw [← map_inv, ← map_inv, ← map_inv]
    exact hf x⁻¹ ((standardCompactPoints F n).inv_mem hx)

/-- The standard compact gives Iwasawa decomposition for the upper chamber. -/
theorem isIwasawaCompact_upper :
    IsIwasawaCompact (Standard.parabolicHom iD ν₀ ∅) (standardCompactPoints F n) :=
  isIwasawaCompact_p F n ⟨∅, Set.empty_subset _⟩

omit [NumberField F] in
/-- At the minimal parabolic the diagonal torus detects the full character space. -/
theorem bijective_restrictToTorus_upper :
    Function.Bijective (restrictToTorus F iD ν₀ ∅) :=
  bijective_restrictToTorus_empty parabolicSpacesComparison F GLG
    (isConnectedReductive_generalLinear F (Fin n)) _ iD
    (isMaximalSplitTorus_diagonalTorus F) ν₀ (upperCocharacter_generic F n)

/-- The actual minimal height for the upper chamber and a stable Iwasawa compact
intertwines pinned inverse transpose with negated reversal. -/
def PinnedHeightStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (e : groupScheme (Fin n) (CommRingCat.of F) ≅ groupScheme (Fin n) (CommRingCat.of F)),
  IsPinned e →
  let i := diagonalTorus (Fin n) (CommRingCat.of F)
  let ν := upperCocharacter F n
  let hi := isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  ∀ (K : Subgroup (AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F))))
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)),
    (∀ x ∈ K, adelicPointsIso F e x ∈ K) →
      ∀ x, height hi hK hρ (adelicPointsIso F e x) = reverseParameter F n (height hi hK hρ x)

/-- Specialization to the standard compact, with no stability or Iwasawa assumptions. -/
theorem height_pinned_standard (h : PinnedHeightStatement.{u})
    (e : GLG ≅ GLG) (he : IsPinned e) (x : AdelicGroupPoints F GLG) :
    let H := height (isMaximalSplitTorus_diagonalTorus F)
      (isIwasawaCompact_upper F n) (bijective_restrictToTorus_upper F n)
    H (adelicPointsIso F e x) = reverseParameter F n (H x) :=
  h F n e he _ _ _ (adelicPointsIso_pinned_mem_standardCompactPoints F n e he) x

open GroupScheme.ArthurRelative
set_option backward.isDefEq.respectTransparency true

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "Δ" => simpleRelativeRoots iD ν₀
local notation "hred" => isConnectedReductive_generalLinear F (Fin n)
local notation "htor" => isMaximalSplitTorus_diagonalTorus (n := Fin n) F

omit [NumberField F] in
/-- The hatted cone appearing in the absolute truncation. -/
theorem tauHat_reverseParameter (h : PinnedConeStatement.{u})
    (D : RelativeRootReflectionData iD) (J : Set (characterLattice 𝔻)) (hJ : J ⊆ Δ)
    (v : V 𝔻) :
    tauHat hred htor ν₀ D (reverseCharacter F n '' J) Δ (reverseParameter F n v) =
      tauHat hred htor ν₀ D J Δ v := by
  simpa only [reverseCharacter_simpleRelativeRoots, map_zero, sub_zero] using
    (h F n D Δ (Set.Subset.refl _)).2 J hJ v 0

omit [NumberField F] in
theorem weight_reverseParameter (h : PinnedConeStatement.{u})
    (D : RelativeRootReflectionData iD) {α : characterLattice 𝔻} (hα : α ∈ Δ)
    (v : V 𝔻) :
    weight hred htor ν₀ D Δ (reverseCharacter F n α) (reverseParameter F n v) =
      weight hred htor ν₀ D Δ α v := by
  simpa only [reverseCharacter_simpleRelativeRoots] using
    (h F n D Δ (Set.Subset.refl _)).1 α hα v

/-- Applying both comparisons transports the point and the truncation parameter
in the same direction in the summand for a standard parabolic. -/
theorem tauHat_height_pinned (hc : PinnedConeStatement.{u}) (hh : PinnedHeightStatement.{u})
    (D : RelativeRootReflectionData iD) (e : GLG ≅ GLG) (he : IsPinned e)
    {K : Subgroup (AdelicGroupPoints F GLG)}
    (hK : IsIwasawaCompact (Standard.parabolicHom iD ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F iD ν₀ ∅))
    (hs : ∀ k ∈ K, adelicPointsIso F e k ∈ K)
    (J : Set (characterLattice 𝔻)) (hJ : J ⊆ Δ) (T : V 𝔻) (x : AdelicGroupPoints F GLG) :
    tauHat hred htor ν₀ D (reverseCharacter F n '' J) Δ
        (height htor hK hρ (adelicPointsIso F e x) - reverseParameter F n T) =
      tauHat hred htor ν₀ D J Δ (height htor hK hρ x - T) := by
  rw [hh F n e he K hK hρ hs x, ← map_sub, tauHat_reverseParameter F n hc D J hJ]

end Langlands.Endoscopy.Truncation
