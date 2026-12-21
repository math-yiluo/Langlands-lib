import Langlands.Endoscopy.Weighted.FaceHeightDifference

/-! # Integrating the decomposed weight over a compact open subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel MeasureTheory GMFamily
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj
open Classical

universe u w
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' L L' M M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance weightFacePointTop : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance weightFacePointGroup : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance weightFacePointMeas : MeasurableSpace (rationalPoints G) := borel _
local instance weightFacePointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance weightFacePointLocal : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

namespace CentralizerChambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {i : M ⟶ G} {i' : M' ⟶ G'} {R' R : Finset E} {b a : Submodule ℝ E}
  (C : CentralizerChambers B B' ψ i i' R' R b a)

/-- The height difference at a chamber is a locally constant function of the point of `G`. -/
theorem isLocallyConstant_differenceHeight (g' : rationalPoints G') (P : Finset E) :
    IsLocallyConstant fun y => C.differenceHeight g' y P := by
  unfold differenceHeight
  split_ifs with hP
  · have h := ((C.pair (C.chamber.symm ⟨P, hP⟩)).Q.locallyConstant_height).comp_continuous
      (continuous_const_mul (rationalPoints.map ψ g'))
    exact h.comp fun H => C.coord (H - ((C.pair (C.chamber.symm ⟨P, hP⟩)).Q'.height g').comp
      (characterRestrict (C.pair (C.chamber.symm ⟨P, hP⟩)).levi))
  · exact IsLocallyConstant.const 0

/-- The height difference family at a face is a locally constant function of the point
of `G`. -/
theorem isLocallyConstant_faceHeight (g' : rationalPoints G') (Q : Finset E) :
    IsLocallyConstant fun y => faceHeight R' b (C.differenceHeight g' y) Q := by
  unfold faceHeight
  split_ifs with hQ
  · exact C.isLocallyConstant_differenceHeight g' _
  · exact IsLocallyConstant.const 0

/-- The factor `u_Q` of the face `Q` at the height differences at `(g', s x)` is integrable
over a compact measurable set of `x`. -/
theorem integrableOn_splittingFunction_faceHeight (Q : Finset E) (K : Set (rationalPoints G))
    (hm : MeasurableSet K) (hc : IsCompact K) (g' : rationalPoints G') (s : rationalPoints G) :
    IntegrableOn (fun x => splittingFunction R' b Q
      (faceHeight R' b (C.differenceHeight g' (s * x)) Q)) K (RationalLie.groupHaar B) := by
  have h := ((C.isLocallyConstant_faceHeight g' Q).comp_continuous
    (continuous_const_mul s)).comp (splittingFunction R' b Q)
  exact h.continuous.continuousOn.integrableOn_compact' hc hm

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The factor `u_Q` of the face `Q` at the height differences is invariant under left
translation of the point of `G'` by `Q'(F)`, for a parabolic pair `D` of the face whose heights
restrict from those of the chamber `faceChamber`. -/
theorem splittingFunction_faceHeight_map_mul [IsAffineHom G'.X.hom]
    (hInv : HeightDifferenceInvariantStatement.{u}) (hG' : IsConnectedReductive G')
    {Q : Finset E} (hQ : ∃ P ∈ parabolics R' b, Q ⊆ P)
    {j : L ⟶ G} {j' : L' ⟶ G'} (D : ParabolicPair B B' ψ j j') (f : M ⟶ L) (f' : M' ⟶ L')
    (hQh : ∀ x, D.Q.height x =
      ((C.pair (C.faceChamber hQ)).Q.height x).comp (characterRestrict f))
    (hQ' : ∀ g', D.Q'.height g' =
      ((C.pair (C.faceChamber hQ)).Q'.height g').comp (characterRestrict f'))
    (hsq : C.levi ≫ f = f' ≫ D.levi)
    (hcoord : ∀ H : rationalCharacters M →+ ℝ, H.comp (characterRestrict f) = 0 →
      (C.coord H : E) ∈ (faceSpace R' b Q)ᗮ)
    (c : rationalPoints D.Q'.P) (g' : rationalPoints G') (y : rationalPoints G) :
    splittingFunction R' b Q
        (faceHeight R' b (C.differenceHeight (rationalPoints.map D.Q'.p c * g') y) Q) =
      splittingFunction R' b Q (faceHeight R' b (C.differenceHeight g' y) Q) := by
  rw [C.faceHeight_differenceHeight hQ, C.faceHeight_differenceHeight hQ,
    ← faceSplitting_comp R' b Q f C.coord hcoord, ← faceSplitting_comp R' b Q f C.coord hcoord,
    ← D.heightDifference_eq_comp (C.pair (C.faceChamber hQ)) f f' hQh hQ' hsq,
    ← D.heightDifference_eq_comp (C.pair (C.faceChamber hQ)) f f' hQh hQ' hsq,
    hInv D hG' c g' y]

/-- The integral over `K` of the factor `u_Q` of the face `Q` is invariant under left
translation of the point of `G'` by `Q'(F)` (Waldspurger 2009, §6.9, p. 1808: the elements
`r'` and `u'` drop out of the integral `(15)`). -/
theorem integral_splittingFunction_faceHeight_map_mul [IsAffineHom G'.X.hom]
    (hInv : HeightDifferenceInvariantStatement.{u}) (hG' : IsConnectedReductive G')
    {Q : Finset E} (hQ : ∃ P ∈ parabolics R' b, Q ⊆ P)
    {j : L ⟶ G} {j' : L' ⟶ G'} (D : ParabolicPair B B' ψ j j') (f : M ⟶ L) (f' : M' ⟶ L')
    (hQh : ∀ x, D.Q.height x =
      ((C.pair (C.faceChamber hQ)).Q.height x).comp (characterRestrict f))
    (hQ' : ∀ g', D.Q'.height g' =
      ((C.pair (C.faceChamber hQ)).Q'.height g').comp (characterRestrict f'))
    (hsq : C.levi ≫ f = f' ≫ D.levi)
    (hcoord : ∀ H : rationalCharacters M →+ ℝ, H.comp (characterRestrict f) = 0 →
      (C.coord H : E) ∈ (faceSpace R' b Q)ᗮ)
    (K : Set (rationalPoints G)) (c : rationalPoints D.Q'.P) (g' : rationalPoints G')
    (s : rationalPoints G) :
    ∫ x in K, splittingFunction R' b Q
        (faceHeight R' b (C.differenceHeight (rationalPoints.map D.Q'.p c * g') (s * x)) Q)
        ∂(RationalLie.groupHaar B) =
      ∫ x in K, splittingFunction R' b Q
        (faceHeight R' b (C.differenceHeight g' (s * x)) Q) ∂(RationalLie.groupHaar B) := by
  simp_rw [C.splittingFunction_faceHeight_map_mul hInv hG' hQ D f f' hQh hQ' hsq hcoord c g']

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The parabolic pair of a face `Q` of the ambient arrangement `(R', b)`: parabolics `Q ⊇ P`
of `G` and `Q' ⊇ P'` of `G'` with Levi components `L ⊇ M` and `L' ⊇ M'`, where `(P, P')` is the
pair of the chamber `faceChamber` at which `faceHeight` evaluates. The heights for `Q` and `Q'`
are those for `P` and `P'` restricted to the rational characters of `L` and `L'`, the Levi
maps form a commutative square, and heights of `M` vanishing on the rational characters of `L`
have coordinates orthogonal to `𝔞_Q = faceSpace R' b Q`. -/
structure FacePair (Q : Finset E) where
  /-- The Levi component of `Q`. -/
  L : GroupScheme (Spec (CommRingCat.of F))
  /-- The Levi component of `Q'`. -/
  L' : GroupScheme (Spec (CommRingCat.of F))
  /-- The embedding of `L` in `G`. -/
  j : L ⟶ G
  /-- The embedding of `L'` in `G'`. -/
  j' : L' ⟶ G'
  /-- The parabolics `Q` of `G` and `Q'` of `G'`. -/
  pair : ParabolicPair B B' ψ j j'
  /-- The inclusion of `M` in `L`. -/
  levi : M ⟶ L
  /-- The inclusion of `M'` in `L'`. -/
  levi' : M' ⟶ L'
  chamber : ∃ P ∈ parabolics R' b, Q ⊆ P
  height : ∀ x, pair.Q.height x =
    ((C.pair (C.faceChamber chamber)).Q.height x).comp (characterRestrict levi)
  height' : ∀ g', pair.Q'.height g' =
    ((C.pair (C.faceChamber chamber)).Q'.height g').comp (characterRestrict levi')
  square : C.levi ≫ levi = levi' ≫ pair.levi
  coord : ∀ H : rationalCharacters M →+ ℝ, H.comp (characterRestrict levi) = 0 →
    (C.coord H : E) ∈ (faceSpace R' b Q)ᗮ

section Volume

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

/-- **Decomposition of the integral of the weight** (Waldspurger 2009, §6.9, p. 1807, the
decomposition of `J_{v'}` into the integrals `J_{v',Q,S'}`, integrated in `x`). The integral
over a compact open set `K` of the weight `v^G_M(ψ(g') s x)` is
`∑_{Q ∈ 𝓕(M)} ∑_{S'} d^Q_{M'}(M, S') v^{S'}_{M'}(g') ∫_K u_Q(H_Q(ψ(g') s x) - H'_{Q'}(g')) dx`,
where the inner sum over `S'` is `descentWeight` at the centralizer heights of `g'`. -/
theorem integral_weight_vertex_map_mul (hS : SplittingAtZeroStatement.{w}) (hR' : IsRootSet R')
    (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hRR' : R ⊆ R')
    (hba : b ≤ a) (K : Set (rationalPoints G)) (ho : IsOpen K) (hc : IsCompact K)
    (g' : rationalPoints G') (s : rationalPoints G)
    (hpos : ∀ x ∈ K,
      IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * (s * x))))
    (hH' : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g'))
    (hH : IsPositiveOrthogonalSet R a (-C.centralizerHeight g')) {ξ : Finset E → E}
    (hξ : ∀ Q ∈ faces R' b, IsTransverseOffset (leviRoots R (centralizerFace R Q)) b a (ξ Q)) :
    ∫ x in K, (arthurWeight volume
        (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ)
        ∂(RationalLie.groupHaar B) =
      ∑ Q ∈ faces R' b,
        descentWeight (leviRoots R (centralizerFace R Q)) b (centralSpace (leviRoots R' Q)) a
            (ξ Q) (fun S => C.centralizerHeight g' (centralizerFace R Q ∪ S)) *
          ∫ x in K, splittingFunction R' b Q
            (faceHeight R' b (C.differenceHeight g' (s * x)) Q) ∂(RationalLie.groupHaar B) := by
  rw [setIntegral_congr_fun ho.measurableSet fun x hx =>
    C.weight_vertex_map_mul hS hR' hb hR ha hRR' hba g' (s * x) (hpos x hx) hH' hH hξ]
  unfold splitDescentWeight
  rw [integral_finsetSum _ fun Q _ =>
    (C.integrableOn_splittingFunction_faceHeight Q K ho.measurableSet hc g' s).const_mul _]
  simp_rw [integral_const_mul]

/-- **The integral of the weight as a sum over faces of the functions `χ`** (Waldspurger 2009,
§6.9, formulas (14), (15) and p. 1809). Let `K` be a compact open subgroup of `G(F)`. Suppose
that for each face `Q` of `(R', b)` the point `g'` factors as `c_Q h_Q` with `c_Q ∈ Q'(F)`
for the parabolic pair `D_Q` of the face, and that `ψ(h_Q) s = t_Q s x_Q` with `x_Q ∈ K`
(Waldspurger's (17), with `h_Q = n' y'`, `s = ν` and `t_Q = μ`). Then the integral over `K`
of the weight `v^G_M(ψ(g') s x)` is
`mes(K) ∑_{Q ∈ 𝓕(M)} ∑_{S'} d^Q_{M'}(M, S') v^{S'}_{M'}(g') χ_Q(H_{Q'}(h_Q))`, where `χ_Q` is
`heightCharacter` of `D_Q` for the translate `t_Q s` and the function `faceSplitting` of
`u_Q`. -/
theorem integral_weight_vertex_eq_sum_heightCharacter [IsAffineHom G'.X.hom]
    (hS : SplittingAtZeroStatement.{w}) (hInv : HeightDifferenceInvariantStatement.{u})
    (hG' : IsConnectedReductive G') (hR' : IsRootSet R')
    (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hRR' : R ⊆ R')
    (hba : b ≤ a) (K : Subgroup (rationalPoints G)) (ho : IsOpen (K : Set (rationalPoints G)))
    (hc : IsCompact (K : Set (rationalPoints G))) (g' : rationalPoints G') (s : rationalPoints G)
    (hpos : ∀ x ∈ K,
      IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * (s * x))))
    (hH' : IsPositiveOrthogonalSet R' b (-C.restrictedHeight g'))
    (hH : IsPositiveOrthogonalSet R a (-C.centralizerHeight g')) {ξ : Finset E → E}
    (hξ : ∀ Q ∈ faces R' b, IsTransverseOffset (leviRoots R (centralizerFace R Q)) b a (ξ Q))
    (D : ∀ Q : faces R' b, C.FacePair Q.1)
    (c : ∀ Q : faces R' b, rationalPoints (D Q).pair.Q'.P)
    (h : faces R' b → rationalPoints G')
    (hfac : ∀ Q, g' = rationalPoints.map (D Q).pair.Q'.p (c Q) * h Q)
    (t k : faces R' b → rationalPoints G) (hk : ∀ Q, k Q ∈ K)
    (hpos' : ∀ Q, rationalPoints.map ψ (h Q) * s = t Q * s * k Q) :
    ∫ x in (K : Set (rationalPoints G)), (arthurWeight volume
        (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ)
        ∂(RationalLie.groupHaar B) =
      (RationalLie.groupHaar B).real K • ∑ Q ∈ (faces R' b).attach,
        descentWeight (leviRoots R (centralizerFace R Q.1)) b (centralSpace (leviRoots R' Q.1)) a
            (ξ Q.1) (fun S => C.centralizerHeight g' (centralizerFace R Q.1 ∪ S)) *
          (D Q).pair.heightCharacter K (t Q * s) (faceSplitting R' b Q.1 (D Q).levi C.coord)
            ((D Q).pair.Q'.height (h Q)) := by
  rw [C.integral_weight_vertex_map_mul hS hR' hb hR ha hRR' hba K ho hc g' s hpos hH' hH hξ,
    ← Finset.sum_attach, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hQ := C.integral_faceHeight hInv hG' (D Q).chamber (D Q).pair (D Q).levi (D Q).levi'
    (D Q).height (D Q).height' (D Q).square (D Q).coord K ho hc (c Q) (h Q) s (t Q) (k Q) (hk Q)
    (hpos' Q)
  rw [← hfac Q] at hQ
  rw [hQ, mul_smul_comm]

end Volume

end CentralizerChambers

end Langlands.Endoscopy.Weighted
