import Langlands.Endoscopy.Weighted.WeightFaceDescent
import Langlands.Endoscopy.Weighted.WeightFaceFactorSum

/-! # The face sum with the weights of the faces descended to the centralizer -/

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

/-- `restrictedWeight_eq_sum_faceWeight` for a face `Q` given with a point `q ∈ b` such that
`Q = posSet R' q`. -/
theorem restrictedWeight_eq_descentFaceWeight
    {G₁ G₁' M₁ M₁' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₁.X.hom] [IsAffine G₁.X.left] [LocallyOfFiniteType G₁.X.hom]
    {B₁ : IntegralModel ↥𝒪[F] F G₁} {B₁' : IntegralModel ↥𝒪[F] F G₁'} {ψ : G₁' ⟶ G₁}
    {i₁ : M₁ ⟶ G₁} {i₁' : M₁' ⟶ G₁'} {R' R₀ RH : Finset E} {b a₀ aH : Submodule ℝ E}
    (C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀)
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet RH) (ha : IsLeviSpace RH aH)
    (hba : b ≤ aH) (g' : rationalPoints G₁') {Hc : Finset E → aH}
    (hunder : HeightsUnder R' RH b aH (C.restrictedHeight g') Hc)
    (hH' : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g'))
    (hH : IsPositiveOrthogonalSet RH aH (-Hc)) {Q : Finset E} {q : E} (hq : q ∈ b)
    (hQq : posSet R' q = Q)
    (hz : centralSpace (leviRoots R' Q) ≤ centralSpace (leviRoots RH (posSet RH q)))
    {ξ : E} (hξ : IsTransverseOffset (leviRoots RH (posSet RH q)) b aH ξ)
    {Tl ql : Submodule ℝ E → Set D.I}
    (J : ∀ L, dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0 → Y.Parabolic (Tl L) (ql L))
    (X : ∀ L (hd : dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0),
      (J L hd).FaceChambers (leviRoots RH (posSet RH q)) aH
        (descentSection (leviRoots RH (posSet RH q)) b (centralSpace (leviRoots R' Q)) ξ L))
    (g : rationalPoints Y.C.G)
    (hX : ∀ L (hd : dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0)
      (c : (J L hd).Chambers),
      Hc (posSet RH q ∪ ((X L hd).chamber c).val.val) =
        (X L hd).coord ((Y.parabolics.chart c.val).height g)) :
    C.restrictedWeight g' Q =
      descentFaceWeight (leviRoots RH (posSet RH q)) b (centralSpace (leviRoots R' Q)) aH J g := by
  subst hQq
  exact restrictedWeight_eq_sum_faceWeight C hR' hb hR ha hba g' hunder hH' hH hq hz hξ J X g hX

/-- The face sum of Waldspurger 2009, §6.9, p. 1807 (after (13)) with the weight of each face
descended to the centralizer by 6.8(12): the sum over the faces `Q` of `(R', b)` of
`∑_L d_b(z_Q, a_H, L) v^{S_L}(g)` (`descentFaceWeight` for the face `posSet R_H (q Q)` of
`(R_H, a_H)`, with `z_Q` the central space of the Levi roots of `Q` and the rational parabolics
`J Q L`) times the factor `Φ_Q(g')` of the face, with ambient heights measured from `l₀`. -/
def descentFaceSum {G₁ G₁' M₁ M₁' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₁.X.hom] [IsAffine G₁.X.left] [LocallyOfFiniteType G₁.X.hom]
    {B₁ : IntegralModel ↥𝒪[F] F G₁} {B₁' : IntegralModel ↥𝒪[F] F G₁'} {ψ : G₁' ⟶ G₁}
    {i₁ : M₁ ⟶ G₁} {i₁' : M₁' ⟶ G₁'} {R' R₀ : Finset E} {b a₀ : Submodule ℝ E}
    (C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀) (RH : Finset E) (aH : Submodule ℝ E)
    (q : Finset E → E) {Tl ql : Finset E → Submodule ℝ E → Set D.I}
    (J : ∀ Q L, dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0 →
      Y.Parabolic (Tl Q L) (ql Q L))
    (g : rationalPoints Y.C.G) (K : Subgroup (rationalPoints G₁)) (l₀ : rationalPoints M₁)
    (s : rationalPoints G₁) (g' : rationalPoints G₁') : ℂ :=
  ∑ Q ∈ faces R' b,
    descentFaceWeight (leviRoots RH (posSet RH (q Q))) b (centralSpace (leviRoots R' Q)) aH
      (J Q) g * C.offsetFactor Q K l₀ s g'

/-- **The face sum with descended weights** (Waldspurger 2009, §6.9, p. 1807: the
decomposition after (13) with the weights of the faces descended by 6.8(12)). For each face
`Q` of `(R', b)` let `q Q ∈ b` be a point with `Q = posSet R' (q Q)`, `ξ Q` a transverse
offset, and `J Q L`, `X Q L` the rational parabolics and chamber data of
`restrictedWeight_eq_sum_faceWeight` for `Q`. Then the face sum `C.offsetFaceSum K l₀ s g'` is
`descentFaceSum C RH aH q J g K l₀ s g'`: the restricted weight of each face is replaced by its
descended weight `∑_L d_b(z_Q, a_H, L) v^{S_L}(g)`. -/
theorem offsetFaceSum_eq_sum_descentFaceWeight
    {G₁ G₁' M₁ M₁' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₁.X.hom] [IsAffine G₁.X.left] [LocallyOfFiniteType G₁.X.hom]
    {B₁ : IntegralModel ↥𝒪[F] F G₁} {B₁' : IntegralModel ↥𝒪[F] F G₁'} {ψ : G₁' ⟶ G₁}
    {i₁ : M₁ ⟶ G₁} {i₁' : M₁' ⟶ G₁'} {R' R₀ RH : Finset E} {b a₀ aH : Submodule ℝ E}
    (C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀)
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet RH) (ha : IsLeviSpace RH aH)
    (hba : b ≤ aH) (g' : rationalPoints G₁') {Hc : Finset E → aH}
    (hunder : HeightsUnder R' RH b aH (C.restrictedHeight g') Hc)
    (hH' : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g'))
    (hH : IsPositiveOrthogonalSet RH aH (-Hc)) (q : Finset E → E)
    (hq : ∀ Q ∈ faces R' b, q Q ∈ b ∧ posSet R' (q Q) = Q)
    (hz : ∀ Q ∈ faces R' b,
      centralSpace (leviRoots R' Q) ≤ centralSpace (leviRoots RH (posSet RH (q Q))))
    (ξ : Finset E → E)
    (hξ : ∀ Q ∈ faces R' b, IsTransverseOffset (leviRoots RH (posSet RH (q Q))) b aH (ξ Q))
    {Tl ql : Finset E → Submodule ℝ E → Set D.I}
    (J : ∀ Q L, dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0 →
      Y.Parabolic (Tl Q L) (ql Q L))
    (X : ∀ Q L (hd : dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0),
      (J Q L hd).FaceChambers (leviRoots RH (posSet RH (q Q))) aH
        (descentSection (leviRoots RH (posSet RH (q Q))) b (centralSpace (leviRoots R' Q))
          (ξ Q) L))
    (g : rationalPoints Y.C.G)
    (hX : ∀ Q ∈ faces R' b, ∀ L (hd : dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0)
      (c : (J Q L hd).Chambers),
      Hc (posSet RH (q Q) ∪ ((X Q L hd).chamber c).val.val) =
        (X Q L hd).coord ((Y.parabolics.chart c.val).height g))
    (K : Subgroup (rationalPoints G₁)) (l₀ : rationalPoints M₁) (s : rationalPoints G₁) :
    C.offsetFaceSum K l₀ s g' = descentFaceSum C RH aH q J g K l₀ s g' := by
  unfold CentralizerChambers.offsetFaceSum descentFaceSum
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [restrictedWeight_eq_descentFaceWeight C hR' hb hR ha hba g' hunder hH' hH (hq Q hQ).1
    (hq Q hQ).2 (hz Q hQ) (hξ Q hQ) (J Q) (X Q) g (hX Q hQ)]

section Integral

variable {G₁ G₁' M₁ M₁' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G₁.X.hom] [IsAffine G₁.X.left] [LocallyOfFiniteType G₁.X.hom]

local instance faceDescentSumPointTop : TopologicalSpace (rationalPoints G₁) :=
  rationalPointTopology F G₁.X
local instance faceDescentSumPointGroup : IsTopologicalGroup (rationalPoints G₁) :=
  rationalPoint_isTopologicalGroup F G₁
local instance faceDescentSumPointMeas : MeasurableSpace (rationalPoints G₁) := borel _
local instance faceDescentSumPointBorel : BorelSpace (rationalPoints G₁) := ⟨rfl⟩
local instance faceDescentSumPointLocal : LocallyCompactSpace (rationalPoints G₁) :=
  rationalPoint_locallyCompactSpace F G₁
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- **The integral of the weight with the weights of the faces descended to the centralizer**
(Waldspurger 2009, §6.9, pp. 1806–1807: the decomposition after (13), with 6.8(12) applied to
each face). Under the hypotheses of `CentralizerChambers.integral_weight_vertex_eq_offsetFaceSum`
and of `offsetFaceSum_eq_sum_descentFaceWeight`, the integral over `K` of the weight
`v^G_M(ψ(g') s x)` is `descentFaceSum C RH aH q J g K l₀ s g'`, the sum over the faces `Q`
of `(R', b)` of `∑_L d_b(z_Q, a_H, L) v^{S_L}(g)` times the factor `Φ_Q(g')` of the face. -/
theorem integral_weight_vertex_eq_sum_descentFaceWeight (hS : SplittingAtZeroStatement.{w'})
    {B₁ : IntegralModel ↥𝒪[F] F G₁} {B₁' : IntegralModel ↥𝒪[F] F G₁'} {ψ : G₁' ⟶ G₁}
    {i₁ : M₁ ⟶ G₁} {i₁' : M₁' ⟶ G₁'} {R' R₀ RH : Finset E} {b a₀ aH : Submodule ℝ E}
    (C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀)
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet RH) (ha : IsLeviSpace RH aH)
    (hba : b ≤ aH) (g' : rationalPoints G₁') {Hc : Finset E → aH}
    (hunder : HeightsUnder R' RH b aH (C.restrictedHeight g') Hc)
    (hH' : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g'))
    (hH : IsPositiveOrthogonalSet RH aH (-Hc)) (q : Finset E → E)
    (hq : ∀ Q ∈ faces R' b, q Q ∈ b ∧ posSet R' (q Q) = Q)
    (hz : ∀ Q ∈ faces R' b,
      centralSpace (leviRoots R' Q) ≤ centralSpace (leviRoots RH (posSet RH (q Q))))
    (ξ : Finset E → E)
    (hξ : ∀ Q ∈ faces R' b, IsTransverseOffset (leviRoots RH (posSet RH (q Q))) b aH (ξ Q))
    {Tl ql : Finset E → Submodule ℝ E → Set D.I}
    (J : ∀ Q L, dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0 →
      Y.Parabolic (Tl Q L) (ql Q L))
    (X : ∀ Q L (hd : dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0),
      (J Q L hd).FaceChambers (leviRoots RH (posSet RH (q Q))) aH
        (descentSection (leviRoots RH (posSet RH (q Q))) b (centralSpace (leviRoots R' Q))
          (ξ Q) L))
    (g : rationalPoints Y.C.G)
    (hX : ∀ Q ∈ faces R' b, ∀ L (hd : dDescent b (centralSpace (leviRoots R' Q)) aH L ≠ 0)
      (c : (J Q L hd).Chambers),
      Hc (posSet RH (q Q) ∪ ((X Q L hd).chamber c).val.val) =
        (X Q L hd).coord ((Y.parabolics.chart c.val).height g))
    (K : Subgroup (rationalPoints G₁)) (ho : IsOpen (K : Set (rationalPoints G₁)))
    (hc : IsCompact (K : Set (rationalPoints G₁))) (l₀ : rationalPoints M₁)
    (s : rationalPoints G₁)
    (hpos : ∀ x ∈ K,
      IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * (s * x)))) :
    ∫ x in (K : Set (rationalPoints G₁)), (arthurWeight volume
        (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ)
        ∂(RationalLie.groupHaar B₁) = descentFaceSum C RH aH q J g K l₀ s g' := by
  rw [CentralizerChambers.integral_weight_vertex_eq_offsetFaceSum C hS hR' hb K ho hc l₀ g' s
    hpos hH']
  exact offsetFaceSum_eq_sum_descentFaceWeight C hR' hb hR ha hba g' hunder hH' hH q hq hz ξ hξ
    J X g hX K l₀ s

end Integral

end Langlands.Endoscopy.Weighted.Facet
