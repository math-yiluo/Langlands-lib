import Langlands.Stabilization.Local.WeightedPadic.WallProjection
import Langlands.Stabilization.Local.WeightedPadic.WallCharacter
import Langlands.LinearAlgebra.GMFamilyRootWalls
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.StandardLeviStandardFamiliesProof
import Langlands.GroupScheme.Dynamic.LieProof

/-! # Root signs and strict determinant evaluation at adjacent chambers -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace GMFamily

universe u b

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {B : Type b} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {i : S.toGrp ⟶ G} {f : B →ₗ[ℝ] V S} {R P Q : Finset B} {a : Submodule ℝ B} {v : a}
  {ξ ψ ζ : cocharacterLattice S}

/-- Riesz vector of a torus character pulled back to an apartment. -/
def apartmentRoot (f : B →ₗ[ℝ] V S) (α : characterLattice S) : B :=
  (InnerProductSpace.toDual ℝ B).symm (((eval S α).comp f).toContinuousLinearMap)

theorem inner_apartmentRoot (f : B →ₗ[ℝ] V S) (α : characterLattice S) (x : B) :
    ⟪apartmentRoot f α, x⟫ = eval S α (f x) :=
  InnerProductSpace.toDual_symm_apply (x := x) (y := ((eval S α).comp f).toContinuousLinearMap)

theorem apartmentRoot_eq {r : characterLattice S → B}
    (hr : ∀ α y, ⟪r α, y⟫ = eval S α (f y)) : apartmentRoot f = r := by
  funext α
  apply ext_inner_right ℝ
  intro y
  rw [inner_apartmentRoot, hr]

theorem apartmentRoot_neg (f : B →ₗ[ℝ] V S) (α : characterLattice S) :
    apartmentRoot f (-α) = -apartmentRoot f α := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_neg_left, inner_apartmentRoot, inner_apartmentRoot, Geometry.Building.eval_neg_char]

/-- The apartment roots are exactly the vectors obtained from relative roots. -/
def ApartmentRootImage (i : S.toGrp ⟶ G) (f : B →ₗ[ℝ] V S) (R : Finset B) : Prop :=
  ∀ x, x ∈ R ↔ ∃ α ∈ relativeRoots i, apartmentRoot f α = x

/-- The positive roots of a cocharacter are the inverse image of a given face. -/
def RealizesRootSet (i : S.toGrp ⟶ G) (f : B →ₗ[ℝ] V S) (P : Finset B)
    (ξ : cocharacterLattice S) : Prop :=
  ∀ α ∈ relativeRoots i, 0 < latticePairing S α ξ ↔ apartmentRoot f α ∈ P

namespace ApartmentRootImage

private theorem opposite_mem (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ parabolics R a) {x : B} (hx : x ∈ Q) (hn : x ∉ P) : -x ∈ P := by
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hP
  obtain ⟨q, hq, rfl⟩ := mem_parabolics_iff.mp hQ
  obtain ⟨hxR, hxq⟩ := mem_posSet.mp hx
  have hne : restrictedRoot a x ≠ 0 := by
    intro he
    rw [← inner_restrictedRoot_subtype a x (⟨q, hq.1⟩ : a), he, inner_zero_left] at hxq
    exact (lt_irrefl _ hxq)
  refine mem_posSet.mpr ⟨hR.neg_mem hxR, ?_⟩
  rw [inner_neg_left, neg_pos]
  exact lt_of_le_of_ne (le_of_not_gt fun h => hn (mem_posSet.mpr ⟨hxR, h⟩)) (hp.2 x hxR hne)

private theorem positive_on_normal (hP : P ∈ parabolics R a)
    (hv : IsAdjacentAlong R a P Q v) {x : B} (hx : x ∈ P) (hn : x ∉ Q) :
    0 < ⟪x, (v : B)⟫ := by
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hP
  let p' : a := ⟨p, hp.1⟩
  have hpos := simpleRoot_pos (h := p') hv.1
  have hx' := mem_posSet.mp hx
  obtain ⟨t, ht⟩ : ∃ t : ℝ, restrictedRoot a x = t • v := by
    by_contra! h
    exact hn ((hv.2.2 x hx'.1 h).mp hx)
  have hxpos : 0 < ⟪restrictedRoot a x, p'⟫ := by
    rw [inner_restrictedRoot_subtype]
    exact hx'.2
  rw [ht, real_inner_smul_left] at hxpos
  rw [← inner_restrictedRoot_subtype, ht, real_inner_smul_left]
  exact mul_pos (pos_of_mul_pos_left hxpos hpos.le)
    (real_inner_self_pos.mpr (by rintro rfl; simp at hpos))

private theorem exists_crossing (hP : P ∈ parabolics R a) (hQ : Q ∈ parabolics R a)
    (hv : IsAdjacentAlong R a P Q v) : ∃ x ∈ R, x ∈ P ∧ x ∉ Q := by
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv.1).1
  obtain ⟨p, _, rfl⟩ := mem_parabolics_iff.mp hP
  obtain ⟨q, hq, rfl⟩ := mem_parabolics_iff.mp hQ
  refine ⟨x, (mem_posSet.mp hx).1, hx, ?_⟩
  have hpos := simpleRoot_pos (h := (⟨q, hq.1⟩ : a)) hv.2.1
  rw [inner_neg_left, neg_pos, ← he, inner_restrictedRoot_subtype] at hpos
  exact fun h => hpos.not_gt (mem_posSet.mp h).2

private theorem negative_iff (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hξ : RealizesRootSet i f P ξ) {α : characterLattice S} (hα : α ∈ relativeRoots i) :
    latticePairing S α ξ < 0 ↔ -apartmentRoot f α ∈ P := by
  have h := hξ (-α) (relativeRootNegation F G hG S i hi α hα)
  simpa only [map_neg, LinearMap.neg_apply, neg_pos, apartmentRoot_neg] using h

/-- The positive roots on a shared face are the common positive roots.
This yields both root tests for projecting a compact product. -/
theorem signs (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hR : IsRootSet R) (hP : P ∈ parabolics R a) (hQ : Q ∈ parabolics R a)
    (hξ : RealizesRootSet i f P ξ) (hψ : RealizesRootSet i f Q ψ)
    (hζ : RealizesRootSet i f (P ∩ Q) ζ) : WallRootSigns i ξ ψ ζ := by
  constructor
  · intro α hα h
    by_contra! hn
    obtain ⟨hp, hq⟩ := Finset.mem_inter.mp ((negative_iff hG hi hζ hα).mp hn)
    rcases h with h | h
    · exact h.not_gt ((negative_iff hG hi hξ hα).mpr hp)
    · exact h.not_gt ((negative_iff hG hi hψ hα).mpr hq)
  · intro α hα hz h
    have hq := (hψ α hα).mp h
    apply (negative_iff hG hi hξ hα).mpr
    apply opposite_mem hR hP hQ hq
    exact fun hp => (hζ α hα).mpr (Finset.mem_inter.mpr ⟨hp, hq⟩) |>.ne hz.symm

/-- The opposite determinant in the wall Levi evaluates strictly negatively
on the simple restricted root pointing into the first chamber. -/
theorem eval_neg (h : ApartmentRootImage i f R) (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hR : IsRootSet R)
    (hP : P ∈ parabolics R a) (hQ : Q ∈ parabolics R a) (hv : IsAdjacentAlong R a P Q v)
    (hξ : RealizesRootSet i f P ξ) (hψ : RealizesRootSet i f Q ψ)
    (hζ : RealizesRootSet i f (P ∩ Q) ζ)
    [IsAffineHom H.X.hom] {j : H ⟶ G} {s : S.toGrp ⟶ H}
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j)
    (hs : s ≫ j = i) :
    eval S (rationalCharacters.equivCharacterLattice S (positiveWeightCharacter s (-ξ)))
      (f v.val) < 0 := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  have hc := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hj
  have : LocallyOfFiniteType H.X.hom := hc.locallyOfFiniteType
  have hw := relativeRoots_centralizer_factor dynamicLie i s j hs ζ hj
  apply WallDeterminant.eval_neg hi.isSplitSubtorus.1
  · intro α hα hneg
    rw [hw, Set.mem_ofPred_eq] at hα
    have hp := (negative_iff hG hi hξ hα.1).mp hneg
    have hn : -apartmentRoot f α ∉ Q := fun hq =>
      ((negative_iff hG hi hζ hα.1).mpr (Finset.mem_inter.mpr ⟨hp, hq⟩)).ne hα.2
    have hv' := positive_on_normal hP hv hp hn
    rw [inner_neg_left, neg_pos, inner_apartmentRoot] at hv'
    exact hv'.le
  · obtain ⟨x, hxR, hx, hn⟩ := exists_crossing hP hQ hv
    obtain ⟨α, hα, rfl⟩ := (h x).mp hxR
    have hpos := (hξ α hα).mpr hx
    have hw' : latticePairing S α ζ = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos' => hn (Finset.mem_inter.mp
        ((hζ α hα).mp hpos')).2) ?_
      exact (signs hG hi hR hP hQ hξ hψ hζ).face α hα (.inl hpos.le)
    refine ⟨-α, ?_, ?_, ?_⟩
    · rw [hw, Set.mem_ofPred_eq]
      exact ⟨relativeRootNegation F G hG S i hi α hα, by simp [hw']⟩
    · simpa using hpos
    · rw [Geometry.Building.eval_neg_char, neg_lt_zero, ← inner_apartmentRoot]
      exact positive_on_normal hP hv hx hn

end ApartmentRootImage
end Langlands.Stabilization.Local.WeightedPadic
