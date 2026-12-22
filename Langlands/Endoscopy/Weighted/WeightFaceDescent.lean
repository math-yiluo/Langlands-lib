import Langlands.Endoscopy.Weighted.FacetFaceChambers
import Langlands.Endoscopy.Weighted.WeightFaceRestriction

/-! # Descent of the weight of a face to the faces of the centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie
open Classical

universe i x y r u w w'
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The right side of Arthur's descent formula with the weights of the faces read on rational
parabolics: for a root set `R₁` with Levi space `a`, a central space `z ⊆ b` and rational
parabolics `J L` of the realization `Y` for the Levi spaces `L` of `(R₁, a)` with nonzero
descent coefficient, the sum over those `L` of `d_b(z, a, L)` times the face weight of `J L`
at `g`. -/
def descentFaceWeight (R₁ : Finset E) (b z a : Submodule ℝ E) {Tl ql : Submodule ℝ E → Set D.I}
    (J : ∀ L, dDescent b z a L ≠ 0 → Y.Parabolic (Tl L) (ql L)) (g : rationalPoints Y.C.G) : ℂ :=
  ∑ L ∈ leviSpaces R₁ a,
    if hd : dDescent b z a L = 0 then 0 else (dDescent b z a L : ℂ) * ((J L hd).faceWeight g : ℂ)

/-- **The weight of a face as a sum of face weights of the centralizer** (Waldspurger 2009,
§6.9, p. 1807, by the descent formula 6.8(12) of Arthur). Let `C` be the chambers of a Levi subgroup
and of its centralizer, with ambient roots `R'` on `b`, and let `(R_H, a_H)` be a root set of
the centralizer with Levi space `a_H ⊇ b` whose heights `H_c` lie under the restricted heights
of `C` at `g'`. Take a face `Q = posSet R' q` of `(R', b)`, its face `posSet R_H q` of
`(R_H, a_H)`, the central space `z` of the Levi roots of `Q`, and a transverse offset `ξ`. For
each Levi space `L` with nonzero descent coefficient `d_b(z, a_H, L)`, let `J L` be a rational
parabolic of the realization `Y` whose chambers are the chambers of the Levi roots of
`posSet R_H q` containing the descent section `S_L` (the datum `X L`), with heights `H_c` at
`g`. Then the restricted weight of `Q` at `g'` is
`∑_L d_b(z, a_H, L) · v^{S_L}(g)`, the weight `v^{S_L}(g)` being the face weight of `J L`
(`descentFaceWeight`). -/
theorem restrictedWeight_eq_sum_faceWeight
    {G₁ G₁' M₁ M₁' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₁.X.hom] [IsAffine G₁.X.left] [LocallyOfFiniteType G₁.X.hom]
    {B₁ : IntegralModel ↥𝒪[F] F G₁} {B₁' : IntegralModel ↥𝒪[F] F G₁'} {ψ : G₁' ⟶ G₁}
    {i₁ : M₁ ⟶ G₁} {i₁' : M₁' ⟶ G₁'} {R' R₀ RH : Finset E} {b a₀ aH : Submodule ℝ E}
    (C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀)
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet RH) (ha : IsLeviSpace RH aH)
    (hba : b ≤ aH) (g' : rationalPoints G₁') {Hc : Finset E → aH}
    (hunder : HeightsUnder R' RH b aH (C.restrictedHeight g') Hc)
    (hH' : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g'))
    (hH : IsPositiveOrthogonalSet RH aH (-Hc)) {q : E} (hq : q ∈ b)
    (hz : centralSpace (leviRoots R' (posSet R' q)) ≤
      centralSpace (leviRoots RH (posSet RH q)))
    {ξ : E} (hξ : IsTransverseOffset (leviRoots RH (posSet RH q)) b aH ξ)
    {Tl ql : Submodule ℝ E → Set D.I}
    (J : ∀ L, dDescent b (centralSpace (leviRoots R' (posSet R' q))) aH L ≠ 0 →
      Y.Parabolic (Tl L) (ql L))
    (X : ∀ L (hd : dDescent b (centralSpace (leviRoots R' (posSet R' q))) aH L ≠ 0),
      (J L hd).FaceChambers (leviRoots RH (posSet RH q)) aH
        (descentSection (leviRoots RH (posSet RH q)) b
          (centralSpace (leviRoots R' (posSet R' q))) ξ L))
    (g : rationalPoints Y.C.G)
    (hX : ∀ L (hd : dDescent b (centralSpace (leviRoots R' (posSet R' q))) aH L ≠ 0)
      (c : (J L hd).Chambers),
      Hc (posSet RH q ∪ ((X L hd).chamber c).val.val) =
        (X L hd).coord ((Y.parabolics.chart c.val).height g)) :
    C.restrictedWeight g' (posSet R' q) =
      descentFaceWeight (leviRoots RH (posSet RH q)) b
        (centralSpace (leviRoots R' (posSet R' q))) aH J g := by
  have hQ : posSet R' q ∈ faces R' b := mem_faces_iff.mpr ⟨q, hq, rfl⟩
  have hQ' : posSet RH q ∈ faces RH aH := mem_faces_iff.mpr ⟨q, hba hq, rfl⟩
  have hRQ := isRootSet_leviRoots hR hQ'
  have haQ := isLeviSpace_leviRoots_of_mem_faces hR ha hQ'
  have hzb : centralSpace (leviRoots R' (posSet R' q)) ≤ b :=
    centralSpace_le_of_isLeviSpace (isLeviSpace_leviRoots_of_mem_faces hR' hb hQ)
  have hdesc := hunder.descent_on_face hR' hb hR ha hba hH' hH hq hz hξ
  unfold CentralizerChambers.restrictedWeight
  rw [hdesc]
  unfold descentWeight descentFaceWeight
  refine Finset.sum_congr rfl fun L hL => ?_
  by_cases hd : dDescent b (centralSpace (leviRoots R' (posSet R' q))) aH L = 0
  · simp [hd]
  · simp only [hd, ↓reduceDIte]
    obtain ⟨hF, -⟩ := faceSpace_descentSection hRQ haQ hz hzb hba hξ hL hd
    rw [(X L hd).faceWeight_eq_twistedWeight weightHull.{w'} hRQ haQ hF g
      (fun S => Hc (posSet RH q ∪ S)) (hX L hd) (isPositiveOrthogonalSet_face hR hQ' hH)]

end Langlands.Endoscopy.Weighted.Facet
