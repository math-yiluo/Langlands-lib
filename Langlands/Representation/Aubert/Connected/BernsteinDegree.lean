import Langlands.GroupScheme.Rational.RelativeRankProof
import Langlands.Representation.Aubert.General.RationalAubertSupportIso
import Langlands.Representation.Aubert.General.RationalFaceRoots
import Langlands.Representation.Plancherel.RationalCharacterTensorParameterProof
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # The cohomological degree at a cuspidal support size -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands
open GroupScheme Plancherel

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The number of coordinates of the unramified character torus is the
rank of the rational characters, including for anisotropic centre. -/
theorem Plancherel.rationalImageRank_eq_rationalCharacterRank
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (hG : IsConnectedReductive G) : rationalImageRank G = rationalCharacterRank G := by
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice k G hG
  obtain ⟨ifree, ifin⟩ := rationalReductiveImage_free_finite G hG
  have detect : RationalValuationDetects G := fun _ hχ =>
    RationalValuationDetection.exists_rationalCharacterValuation_ne_zero_of_centralTorusCharacter
      centralTorusCharacter hG hχ
  have h₁ := LinearMap.finrank_le_finrank_of_injective (rationalImageIntegerDual_injective G)
  have h₂ := LinearMap.finrank_le_finrank_of_injective (rationalImageIntegerDual_flip_injective G detect)
  rw [Module.finrank_linearMap_self] at h₁ h₂
  rw [rationalCharacterRank, Module.finrank_baseChange]
  exact le_antisymm h₁ h₂

namespace Aubert.General.RationalPointFamily

/-- Degree indexed by the number `t` of retained simple roots, with the
full split rank of the maximal split torus as origin. -/
def rationalBernsteinDegree (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : ℕ) : ℕ :=
  splitTorusRank T - t

variable {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

include hν in
/-- The split centre contributes the shift from the terminal Aubert degree. -/
theorem rationalBernsteinDegree_eq_shift (I : Finset (aubertRoots hG i ν)) :
    rationalBernsteinDegree T I.card = rationalCharacterRank G + rationalAubertDegree hG i ν hi I := by
  have := hG.isAffineHom
  have := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  have ht := (relativeRankIdentity k G hG T i hi).2.2.2.2.1
  rw [(relativeSimpleRootBasis k G hG T i hi ν hν).2.2, Nat.card_eq_fintype_card] at ht
  change splitTorusRank T = Fintype.card (aubertRoots hG i ν) + rationalCharacterRank G at ht
  change splitTorusRank T - I.card = rationalCharacterRank G +
    (Fintype.card (aubertRoots hG i ν) - I.card)
  have := Finset.card_le_univ I
  omega

include hi hν in
/-- The same degree counts rational characters of the actual standard Levi. -/
theorem rationalBernsteinDegree_eq_levi (I : Finset (aubertRoots hG i ν)) :
    haveI := hG.isAffineHom
    rationalBernsteinDegree T I.card =
      rationalCharacterRank (Standard.leviScheme i ν (rootSet i ν I)) := by
  have := hG.isAffineHom
  let L := Standard.leviScheme i ν (rootSet i ν I)
  have hL := aubertLeviScheme_isConnectedReductive hG i ν hi hν I
  have := hL.isAffineHom
  let j := leviAubertTorus hG i ν I
  have hj := leviAubertTorus_isMaximalSplitTorus hG i ν hi I
  have hν' := leviAubertTorus_isGenericCocharacter hG i ν hi hν I
  have ht := (relativeRankIdentity k L hL T j hj).2.2.2.2.1
  have hc : Nat.card (simpleRelativeRoots j ν) = I.card :=
    (Nat.card_congr (faceLeviRootEquiv i ν hG hi hν I)).trans (by simp)
  rw [(relativeSimpleRootBasis k L hL T j hj ν hν').2.2, hc] at ht
  exact Nat.sub_eq_of_eq_add (ht.trans (Nat.add_comm _ _))

include hi hν in
/-- Dimension in actual unramified character coordinates on the inducing Levi. -/
theorem rationalBernsteinDegree_eq_imageRank
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (I : Finset (aubertRoots hG i ν)) :
    haveI := hG.isAffineHom
    rationalBernsteinDegree T I.card =
      rationalImageRank (Standard.leviScheme i ν (rootSet i ν I)) :=
  (rationalBernsteinDegree_eq_levi hG i ν hi hν I).trans
    (rationalImageRank_eq_rationalCharacterRank
      (aubertLeviScheme_isConnectedReductive hG i ν hi hν I)).symm

include hi hν in
/-- Every split component of the inducing Levi gives the same degree. -/
theorem rationalBernsteinDegree_eq_splitComponent (I : Finset (aubertRoots hG i ν))
    {A : CommGroupScheme (Spec (CommRingCat.of k))}
    (a : A.toGrp ⟶ (haveI := hG.isAffineHom; Standard.leviScheme i ν (rootSet i ν I)))
    (ha : IsSplitComponent a) : rationalBernsteinDegree T I.card = splitTorusRank A := by
  have := hG.isAffineHom
  have hL := aubertLeviScheme_isConnectedReductive hG i ν hi hν I
  have hj := leviAubertTorus_isMaximalSplitTorus hG i ν hi I
  exact (rationalBernsteinDegree_eq_levi hG i ν hi hν I).trans
    (((relativeRankIdentity k _ hL T _ hj).2.2.2.2.2 A a ha).2.2.1)

include hi hν in
/-- Within the standard Levi labelled by `K`, the centre shift changes by
exactly the number of roots removed in passing from the ambient group to `K`. -/
theorem rationalBernsteinDegree_in_levi (K : Finset (aubertRoots hG i ν))
    {t : ℕ} (ht : t ≤ K.card) :
    haveI := hG.isAffineHom
    rationalBernsteinDegree T t =
      rationalCharacterRank (Standard.leviScheme i ν (rootSet i ν K)) + (K.card - t) := by
  have := hG.isAffineHom
  rw [← rationalBernsteinDegree_eq_levi hG i ν hi hν K]
  have ht' := (relativeRankIdentity k G hG T i hi).2.2.2.2.1
  rw [(relativeSimpleRootBasis k G hG T i hi ν hν).2.2] at ht'
  have := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  rw [Nat.card_eq_fintype_card] at ht'
  have hk : K.card ≤ Fintype.card (simpleRelativeRoots i ν) := Finset.card_le_univ K
  unfold rationalBernsteinDegree
  omega

end Aubert.General.RationalPointFamily
end Langlands
