import Langlands.Endoscopy.Weighted.WeightProjection
import Langlands.Endoscopy.Weighted.CentralizerHeight

/-! # Descent of the twisted weight to a centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily
open scoped RealInnerProductSpace
open Classical

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The right side of the weight descent formula: the sum over the Levi spaces `L` of `a` of the
descent coefficient `dDescent b z a L` times the weight of the Levi component of the face
`descentSection R b z ξ L`, at the heights of the chambers containing that face. -/
def descentWeight (R : Finset E) (b z a : Submodule ℝ E) (ξ : E) (H : Finset E → a) : ℂ :=
  ∑ L ∈ leviSpaces R a, (dDescent b z a L : ℂ) *
    twistedWeight (leviRoots R (descentSection R b z ξ L)) a
      (fun S => H (descentSection R b z ξ L ∪ S))

/-- The face identity for the weight of a face at its own Levi space. -/
theorem leviFaceWeight_eq_twistedWeight (hW : WeightHullStatement.{u}) {R : Finset E}
    {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a) {Q : Finset E}
    (hQ : Q ∈ faces R a) {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H)) :
    (leviFaceWeight R a (faceSpace R a Q) (-H) Q : ℂ) =
      twistedWeight (leviRoots R Q) a (fun S => H (Q ∪ S)) :=
  faceWeight_eq_twistedWeight hW hR ha hQ hH

/-- For a transverse offset, the descent section at a Levi space with nonzero coefficient is a
face of `a` whose space is that Levi space. -/
theorem faceSpace_descentSection {R : Finset E} {a b z : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hzb : z ≤ b) (hba : b ≤ a) {ξ : E}
    (hξ : IsTransverseOffset R b a ξ) {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a)
    (hd : dDescent b z a L ≠ 0) :
    descentSection R b z ξ L ∈ faces R a ∧ faceSpace R a (descentSection R b z ξ L) = L := by
  obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hL
  have hLa : faceSpace R a Q₀ ≤ a := faceSpace_le Q₀
  have hzL : z ≤ faceSpace R a Q₀ := hzR.trans (centralSpace_le_faceSpace ha Q₀)
  obtain ⟨p, ⟨hpL, hpA⟩, -⟩ := existsUnique_descentPoint hzb hba hzL hLa hd hξ.1
  rw [descentSection_eq_posSet hzb hba hzL hLa hd hξ.1 hpL hpA]
  have hpa : p ∈ a := hLa hpL.1
  refine ⟨mem_faces_iff.mpr ⟨p, hpa, rfl⟩, ?_⟩
  set L' := faceSpace R a (posSet R p) with hL'
  have hinner0 : ∀ α ∈ leviRoots R (posSet R p), ⟪α, p⟫ = 0 := by
    intro α hα
    obtain ⟨hαR, h1, h2⟩ := Finset.mem_filter.mp hα
    have h1' : ¬ 0 < ⟪α, p⟫ := fun h => h1 (Finset.mem_filter.mpr ⟨hαR, h⟩)
    have h2' : ¬ 0 < ⟪-α, p⟫ := fun h => h2 (Finset.mem_filter.mpr ⟨hR.neg_mem hαR, h⟩)
    rw [inner_neg_left] at h2'
    linarith
  have hpL' : p ∈ L' := by
    refine Submodule.mem_inf.mpr ⟨hpa, ?_⟩
    simp only [Submodule.mem_iInf]
    intro α hα
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hinner0 α hα)
  have hL'L : L' ≤ faceSpace R a Q₀ := by
    have hsub : leviRoots R Q₀ ⊆ leviRoots R (posSet R p) := by
      intro α hα
      have hαR := (Finset.mem_filter.mp hα).1
      have h0 : ⟪α, p⟫ = 0 := by
        have := (Submodule.mem_inf.mp hpL.1).2
        simp only [Submodule.mem_iInf] at this
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (this α hα)
      refine Finset.mem_filter.mpr ⟨hαR, ?_, ?_⟩
      · intro h
        have := (Finset.mem_filter.mp h).2
        linarith
      · intro h
        have := (Finset.mem_filter.mp h).2
        rw [inner_neg_left] at this
        linarith
    intro x hx
    refine Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx).1, ?_⟩
    have := (Submodule.mem_inf.mp hx).2
    simp only [Submodule.mem_iInf] at this ⊢
    intro α hα
    exact this α (hsub hα)
  have hξL' : ξ ∈ b ⊔ L' := by
    refine Submodule.mem_sup.mpr ⟨ξ - p, ?_, p, hpL', sub_add_cancel ξ p⟩
    rw [← neg_sub]
    exact b.neg_mem hpA.1
  have hbL' : b ⊔ L' = a := hξ.2 L' (Finset.mem_image_of_mem _ (mem_faces_iff.mpr ⟨p, hpa, rfl⟩))
    hξL'
  have hzL' : z ≤ L' := hzR.trans (centralSpace_le_faceSpace ha _)
  have hbij := (dDescent_ne_zero_iff hzb hba hzL).mp hd
  have hdim := LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal hLa
  have h2 := Submodule.finrank_add_inf_finrank_orthogonal hzb
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq b L'
  have h4 : Module.finrank ℝ z ≤ Module.finrank ℝ (b ⊓ L' : Submodule ℝ E) :=
    Submodule.finrank_mono (le_inf hzb hzL')
  rw [inf_comm] at h1 h2
  rw [hbL'] at h3
  apply Submodule.eq_of_le_of_finrank_le hL'L
  omega

/-- **Descent of the twisted weight to the centralizer.** If the twisted heights lie under the
centralizer heights, the twisted weight is the sum over the Levi spaces `L` of `a` of the descent
coefficient times the weight of the Levi component of the face selected by a transverse offset,
evaluated at the restricted heights. -/
theorem twistedWeight_eq_sum_descent (hW : WeightHullStatement.{u})
    (hP : WeightProjectionStatement.{u})
    {R' R : Finset E} {b a : Submodule ℝ E} (hR' : IsRootSet R') (hb : IsLeviSpace R' b)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hba : b ≤ a)
    (hzR : centralSpace R' ≤ centralSpace R)
    {H' : Finset E → b} {H : Finset E → a}
    (hH' : IsPositiveOrthogonalSet R' b (-H')) (hH : IsPositiveOrthogonalSet R a (-H))
    (hunder : HeightsUnder R' R b a H' H) {ξ : E} (hξ : IsTransverseOffset R b a ξ) :
    twistedWeight R' b H' = descentWeight R b (centralSpace R') a ξ H := by
  unfold descentWeight
  have hzb : centralSpace R' ≤ b := centralSpace_le_of_isLeviSpace hb
  have hproj := (hP R a b (centralSpace R') hR ha hzR hzb hba).2 ξ hξ (-H) hH
  simp only [Pi.neg_apply] at hproj
  rw [twistedWeight_eq_projectedWeight_of_heightsUnder hW hR' hb hR ha hba hH' hH hunder,
    show relativeSpace R' b = b ⊓ (centralSpace R')ᗮ from rfl, hproj]
  push_cast
  refine Finset.sum_congr rfl fun L hL => ?_
  by_cases hd : dDescent b (centralSpace R') a L = 0
  · simp [hd]
  obtain ⟨hQ, hQL⟩ := faceSpace_descentSection hR ha hzR hzb hba hξ hL hd
  have h := leviFaceWeight_eq_twistedWeight hW hR ha hQ hH
  rw [hQL] at h
  rw [h]

section Heights

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe uF v v'

attribute [local instance] twistedHeightTopology

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M D MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine D.X.left] [IsAffine MD.X.left] {X : Type v} {Y : Type v'}
  {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {R' : Finset E}
  {b : Submodule ℝ E} {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
  {R : Finset E} {a : Submodule ℝ E}

/-- **Weight descent formula** (Waldspurger §4.3, lemma on p. 143) at a point `x` of the
centralizer: the twisted weight of `x` is the sum over the Levi spaces `L` of `a` of the descent
coefficient times the weight `v^{Q_L}_R(x)` of the face selected by `ξ`. -/
theorem CentralizerHeightData.twistedWeight_eq_descentWeight (hW : WeightHullStatement.{u})
    (hP : WeightProjectionStatement.{u}) (C : CentralizerHeightData B U M R' b BD UD MD R a)
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hba : b ≤ a) (hzR : centralSpace R' ≤ centralSpace R) {ξ : E}
    (hξ : IsTransverseOffset R b a ξ) (x : rationalPoints D)
    (hH' : IsPositiveOrthogonalSet R' b (-C.twisted.height (C.j x)))
    (hH : IsPositiveOrthogonalSet R a (-C.centralizer.height x)) :
    twistedWeight R' b (C.twisted.height (C.j x)) =
      descentWeight R b (centralSpace R') a ξ (C.centralizer.height x) :=
  twistedWeight_eq_sum_descent hW hP hR' hb hR ha hba hzR hH' hH (C.heightsUnder x) hξ

end Heights

end Langlands.Endoscopy.Weighted
