import Langlands.Endoscopy.Weighted.WeightFaceOffset

/-! # The factor of a face as a function on the centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel MeasureTheory GMFamily
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj
open Classical

universe u v w
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' L L' M M' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance weightFactorPointTop : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance weightFactorPointGroup : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance weightFactorPointMeas : MeasurableSpace (rationalPoints G) := borel _
local instance weightFactorPointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance weightFactorPointLocal : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

namespace CentralizerChambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {i : M ⟶ G} {i' : M' ⟶ G'} {R' R : Finset E} {b a : Submodule ℝ E}
  (C : CentralizerChambers B B' ψ i i' R' R b a)

/-- The factor `Φ_Q` of the face `Q` (Waldspurger 2009, §6.9, (14)) with the ambient heights
measured from `l₀ ∈ M(F)`: the integral over `K` of `u_Q` at the face height of the height
differences at `g'` and at the point `y` with `ψ(g') y = l₀⁻¹ ψ(g') s x`. -/
def offsetFactor (Q : Finset E) (K : Subgroup (rationalPoints G)) (l₀ : rationalPoints M)
    (s : rationalPoints G) (g' : rationalPoints G') : ℂ :=
  ∫ x in (K : Set (rationalPoints G)), splittingFunction R' b Q
      (faceHeight R' b (C.differenceHeight g' ((rationalPoints.map ψ g')⁻¹ *
        rationalPoints.map i l₀⁻¹ * rationalPoints.map ψ g' * s * x)) Q)
    ∂(RationalLie.groupHaar B)

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- For the data of a face, `u_Q` at the face height of the height differences is the function
`faceSplitting` of the face at the height difference of the face pair. -/
theorem FacePair.splittingFunction_faceHeight {Q : Finset E} (D : C.FacePair Q)
    (g' : rationalPoints G') (y : rationalPoints G) :
    splittingFunction R' b Q (faceHeight R' b (C.differenceHeight g' y) Q) =
      faceSplitting R' b Q D.levi C.coord (D.pair.heightDifference g' y) := by
  rw [C.faceHeight_differenceHeight D.chamber,
    ← faceSplitting_comp R' b Q D.levi C.coord D.coord,
    ← D.pair.heightDifference_eq_comp (C.pair (C.faceChamber D.chamber)) D.levi D.levi'
      D.height D.height' D.square]

/-- **The factor of a face is left invariant under `Q'(F)`** (Waldspurger 2009, §6.9, p. 1808:
`r'` and `u'` drop out of (15)). -/
theorem FacePair.offsetFactor_map_mul [IsAffineHom G'.X.hom]
    (hInv : HeightDifferenceInvariantStatement.{u}) (hG' : IsConnectedReductive G')
    {Q : Finset E} (D : C.FacePair Q) (K : Subgroup (rationalPoints G)) (l₀ : rationalPoints M)
    (s : rationalPoints G) (c : rationalPoints D.pair.Q'.P) (g' : rationalPoints G') :
    C.offsetFactor Q K l₀ s (rationalPoints.map D.pair.Q'.p c * g') =
      C.offsetFactor Q K l₀ s g' := by
  unfold offsetFactor
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [FacePair.splittingFunction_faceHeight C D, FacePair.splittingFunction_faceHeight C D,
    hInv D.pair hG' c g']
  congr 1
  unfold ParabolicPair.heightDifference
  congr 1
  obtain ⟨w, hw⟩ : ∃ w, rationalPoints.map i l₀⁻¹ = w := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, rationalPoints.map ψ (rationalPoints.map D.pair.Q'.p c) = q :=
    ⟨_, rfl⟩
  have hδ : ∀ z, D.pair.Q.height (q * z) = D.pair.Q.height z +
      ((D.pair.Q'.height (rationalPoints.map D.pair.Q'.p c)).comp
        (characterRestrict D.pair.levi) -
        (D.pair.Q'.height 1).comp (characterRestrict D.pair.levi)) := fun z => by
    rw [← hq]
    exact D.pair.height_map_parabolic_mul hInv hG' c z
  have hcw : ∀ z, D.pair.Q.height (w * z) =
      (valuationHeight M l₀⁻¹).comp (characterRestrict D.levi) + D.pair.Q.height z :=
    fun z => by
      rw [← hw]
      exact FacePair.height_map_mul C D l₀⁻¹ z
  rw [hw, map_mul, hq]
  obtain ⟨Z, hZ⟩ : ∃ Z, rationalPoints.map ψ g' * s * x = Z := ⟨_, rfl⟩
  have e1 : rationalPoints.map ψ g' * ((q * rationalPoints.map ψ g')⁻¹ * w *
      (q * rationalPoints.map ψ g') * s * x) = q⁻¹ * (w * (q * Z)) := by
    rw [← hZ]
    group
  have e2 : rationalPoints.map ψ g' * ((rationalPoints.map ψ g')⁻¹ * w *
      rationalPoints.map ψ g' * s * x) = w * Z := by
    rw [← hZ]
    group
  have hz := hδ (q⁻¹ * (w * (q * Z)))
  rw [mul_inv_cancel_left, hcw, hδ] at hz
  rw [e1, e2, hcw, ← add_left_inj ((D.pair.Q'.height (rationalPoints.map D.pair.Q'.p c)).comp
      (characterRestrict D.pair.levi) - (D.pair.Q'.height 1).comp (characterRestrict D.pair.levi)),
    ← hz]
  abel

/-- **The factor of a face on a cell** (Waldspurger 2009, §6.9, (15)–(17)). If
`ψ(h) s = t s k` with `k ∈ K`, the factor of the face at `h` is `mes(K)` times the function
`χ_Q` of the face, with the heights measured from `l₀`, at the translate `t s` and the height
`H_{Q'}(h)`. -/
theorem FacePair.offsetFactor_eq_offsetCharacter [IsAffineHom G'.X.hom]
    (hInv : HeightDifferenceInvariantStatement.{u}) (hG' : IsConnectedReductive G')
    {Q : Finset E} (D : C.FacePair Q) (K : Subgroup (rationalPoints G))
    (ho : IsOpen (K : Set (rationalPoints G))) (hc : IsCompact (K : Set (rationalPoints G)))
    (l₀ : rationalPoints M) (s : rationalPoints G) (h : rationalPoints G')
    (t k : rationalPoints G) (hk : k ∈ K) (hpos : rationalPoints.map ψ h * s = t * s * k) :
    C.offsetFactor Q K l₀ s h =
      (RationalLie.groupHaar B).real K • D.offsetCharacter C K l₀ (t * s) (D.pair.Q'.height h) := by
  unfold offsetFactor FacePair.offsetCharacter
  obtain ⟨w, hw⟩ : ∃ w, rationalPoints.map i l₀⁻¹ = w := ⟨_, rfl⟩
  rw [hw]
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, (rationalPoints.map ψ h)⁻¹ * w * rationalPoints.map ψ h * s = s₁ :=
    ⟨_, rfl⟩
  have ht : t = rationalPoints.map ψ h * s * k⁻¹ * s⁻¹ := by
    rw [hpos]
    group
  have hpos₁ : rationalPoints.map ψ h * s₁ = w * (t * s) * s₁⁻¹ * s₁ * k := by
    rw [← hs₁, ht]
    group
  have key := C.integral_faceHeight hInv hG' D.chamber D.pair D.levi D.levi' D.height D.height'
    D.square D.coord K ho hc 1 h s₁ (w * (t * s) * s₁⁻¹) k hk hpos₁
  rw [map_one, one_mul, inv_mul_cancel_right] at key
  rw [hs₁]
  exact key

end CentralizerChambers

end Langlands.Endoscopy.Weighted
