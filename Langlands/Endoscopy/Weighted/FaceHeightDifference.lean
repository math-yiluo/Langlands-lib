import Langlands.Endoscopy.Weighted.HeightDifferenceIntegral
import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.LinearAlgebra.GMFamiliesFaces
import Langlands.Endoscopy.Weighted.CentralizerChambers

/-! # Height differences at a face and at a chamber -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel MeasureTheory GMFamily
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false

section Euclidean

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)

/-- Waldspurger's `u_Q(X)` depends on `X ∈ 𝔞_M` only through its projection to `𝔞_Q`. -/
theorem splittingFunction_eq_of_sub_mem_orthogonal (Q : Finset E) {X Y : a}
    (h : (X : E) - Y ∈ (faceSpace R a Q)ᗮ) :
    splittingFunction R a Q X = splittingFunction R a Q Y := by
  unfold splittingFunction
  congr 1
  funext Λ
  unfold dPrime
  refine Finset.sum_congr rfl fun Q' hQ' => ?_
  have hsub : Q' ⊆ Q := by
    simp only [Finset.mem_filter] at hQ'
    exact hQ'.2
  have h' : (X : E) - Y ∈ (faceSpace R a Q')ᗮ := Submodule.orthogonal_le (faceSpace_mono hsub) h
  have hp : (faceSpace R a Q').starProjection (X : E) =
      (faceSpace R a Q').starProjection (Y : E) := by
    rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
    exact h'
  unfold famRestrict heightFamily
  split_ifs with hP
  · simp only [paramProj, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hp]
  · rfl

end Euclidean

section FaceSplitting

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type u} [Field F] {L M : GroupScheme (Spec (CommRingCat.of F))}

open Classical in
/-- Waldspurger's `u_Q` as a function of the heights for the Levi `L` of a face `Q`: the value
of `splittingFunction R b Q` at the coordinates `coord H` of any height `H` for `M` restricting
to the given height for `L` (`0` if there is none). -/
def faceSplitting (R : Finset E) (b : Submodule ℝ E) (Q : Finset E) (f : M ⟶ L)
    (coord : (rationalCharacters M →+ ℝ) →ₗ[ℝ] b) (H : rationalCharacters L →+ ℝ) : ℂ :=
  if h : ∃ H' : rationalCharacters M →+ ℝ, H'.comp (characterRestrict f) = H then
    splittingFunction R b Q (coord h.choose) else 0

/-- If heights for `M` vanishing on the rational characters of `L` have coordinates orthogonal
to `𝔞_Q`, then `faceSplitting` at the restriction of `H` is `u_Q` at the coordinates of `H`. -/
theorem faceSplitting_comp (R : Finset E) (b : Submodule ℝ E) (Q : Finset E) (f : M ⟶ L)
    (coord : (rationalCharacters M →+ ℝ) →ₗ[ℝ] b)
    (hcoord : ∀ H : rationalCharacters M →+ ℝ, H.comp (characterRestrict f) = 0 →
      (coord H : E) ∈ (faceSpace R b Q)ᗮ)
    (H : rationalCharacters M →+ ℝ) :
    faceSplitting R b Q f coord (H.comp (characterRestrict f)) =
      splittingFunction R b Q (coord H) := by
  have h : ∃ H' : rationalCharacters M →+ ℝ,
      H'.comp (characterRestrict f) = H.comp (characterRestrict f) := ⟨H, rfl⟩
  rw [faceSplitting]
  split_ifs with h0
  · apply splittingFunction_eq_of_sub_mem_orthogonal
    have hz := hcoord (h0.choose - H) (by rw [AddMonoidHom.sub_comp, h0.choose_spec, sub_self])
    simpa only [map_sub, Submodule.coe_sub] using hz
  · exact absurd h h0

end FaceSplitting

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' L L' M M' : GroupScheme (Spec (CommRingCat.of F))}

/-- The height of a point of the integral model is zero. -/
theorem LocalParabolic.height_eq_zero_of_mem [IsAffineHom G.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (D : LocalParabolic B i)
    {k : rationalPoints G} (hk : k ∈ B.integralPoints) : D.height k = 0 := by
  rw [D.height_eq k 1 (by simpa using hk), map_one]
  simp [valuationHeight]

namespace ParabolicPair

/-- For parabolics `Q' ⊆ Q` of the same group `G` (a parabolic pair over the identity of `G`),
the height relative to `Q` is the height relative to `Q'` restricted to the rational
characters of the Levi component of `Q`. -/
theorem height_eq_comp_of_id (hInv : HeightDifferenceInvariantStatement.{u}) [IsAffineHom G.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} {j : L ⟶ G} {j' : L' ⟶ G} (D : ParabolicPair B B (𝟙 G) j j')
    (hG : IsConnectedReductive G) (g : rationalPoints G) :
    D.Q.height g = (D.Q'.height g).comp (characterRestrict D.levi) := by
  obtain ⟨_, ⟨c, rfl⟩, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp D.Q'.covering g
  have hid : ∀ x : rationalPoints G, rationalPoints.map (𝟙 G) x = x := fun x => by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have h := hInv D hG c k 1
  simp only [heightDifference, hid, mul_one, D.Q.height_eq_zero_of_mem hk,
    D.Q'.height_eq_zero_of_mem hk, AddMonoidHom.zero_comp, sub_zero] at h
  exact sub_eq_zero.mp h

variable {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {j : L ⟶ G} {j' : L' ⟶ G'} {i : M ⟶ G} {i' : M' ⟶ G'}

/-- The height difference of a face pair `(Q, Q')` is the height difference of a chamber pair
`(P, P')` with `P ⊆ Q`, `P' ⊆ Q'` restricted to the rational characters of the Levi `L` of
`Q`, when the heights restrict (`hQ`, `hQ'`) and the Levi maps form a commutative square. -/
theorem heightDifference_eq_comp (D : ParabolicPair B B' ψ j j') (P : ParabolicPair B B' ψ i i')
    (f : M ⟶ L) (f' : M' ⟶ L')
    (hQ : ∀ x, D.Q.height x = (P.Q.height x).comp (characterRestrict f))
    (hQ' : ∀ g', D.Q'.height g' = (P.Q'.height g').comp (characterRestrict f'))
    (hsq : P.levi ≫ f = f' ≫ D.levi) (g' : rationalPoints G') (h : rationalPoints G) :
    D.heightDifference g' h = (P.heightDifference g' h).comp (characterRestrict f) := by
  unfold heightDifference
  rw [AddMonoidHom.sub_comp, ← hQ, AddMonoidHom.comp_assoc, ← characterRestrict_comp, hsq,
    characterRestrict_comp, ← AddMonoidHom.comp_assoc, ← hQ']

end ParabolicPair


variable [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance faceHeightPointTop : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance faceHeightPointGroup : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance faceHeightPointMeas : MeasurableSpace (rationalPoints G) := borel _
local instance faceHeightPointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance faceHeightPointLocal : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

namespace ParabolicPair

variable {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {j : L ⟶ G} {j' : L' ⟶ G'} {i : M ⟶ G} {i' : M' ⟶ G'}

/-- The integral `(15)` of Waldspurger 2009, §6.9, for the term `u_Q` of the decomposition of
the weight on p. 1807, whose argument is the coordinate vector of the height difference of a
chamber pair `(P, P')` contained in the face pair `(Q, Q')`: it is the mass of `K` times
`χ(H_{Q'}(g'))` for the function `faceSplitting` of the heights of the Levi of `Q`. -/
theorem integral_splittingFunction [IsAffineHom G'.X.hom]
    (hInv : HeightDifferenceInvariantStatement.{u}) (hG' : IsConnectedReductive G')
    (D : ParabolicPair B B' ψ j j') (P : ParabolicPair B B' ψ i i') (f : M ⟶ L) (f' : M' ⟶ L')
    (hQ : ∀ x, D.Q.height x = (P.Q.height x).comp (characterRestrict f))
    (hQ' : ∀ g', D.Q'.height g' = (P.Q'.height g').comp (characterRestrict f'))
    (hsq : P.levi ≫ f = f' ≫ D.levi)
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (b : Submodule ℝ E) (Q : Finset E)
    (coord : (rationalCharacters M →+ ℝ) →ₗ[ℝ] b)
    (hcoord : ∀ H : rationalCharacters M →+ ℝ, H.comp (characterRestrict f) = 0 →
      (coord H : E) ∈ (faceSpace R b Q)ᗮ)
    (K : Subgroup (rationalPoints G)) (ho : IsOpen (K : Set (rationalPoints G)))
    (hc : IsCompact (K : Set (rationalPoints G))) (c : rationalPoints D.Q'.P)
    (g' : rationalPoints G') (s t x₁ : rationalPoints G) (hx₁ : x₁ ∈ K)
    (hpos : rationalPoints.map ψ g' * s = t * s * x₁) :
    ∫ x in (K : Set (rationalPoints G)),
        splittingFunction R b Q
          (coord (P.heightDifference (rationalPoints.map D.Q'.p c * g') (s * x)))
          ∂(RationalLie.groupHaar B) =
      (RationalLie.groupHaar B).real K •
        D.heightCharacter K (t * s) (faceSplitting R b Q f coord) (D.Q'.height g') := by
  have hint : ∀ x, splittingFunction R b Q
      (coord (P.heightDifference (rationalPoints.map D.Q'.p c * g') (s * x))) =
      faceSplitting R b Q f coord
        (D.heightDifference (rationalPoints.map D.Q'.p c * g') (s * x)) := by
    intro x
    rw [D.heightDifference_eq_comp P f f' hQ hQ' hsq, faceSplitting_comp R b Q f coord hcoord]
  simp_rw [hint]
  exact D.integral_heightDifference hInv hG' K ho hc c g' s t x₁ hx₁ hpos _

end ParabolicPair

namespace CentralizerChambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {i : M ⟶ G} {i' : M' ⟶ G'} {R' R : Finset E} {b a : Submodule ℝ E}
  (C : CentralizerChambers B B' ψ i i' R' R b a)

/-- The ambient chamber `P ⊇ Q` at which `faceHeight` evaluates a family at the face `Q`. -/
def faceChamber {Q : Finset E} (hQ : ∃ P ∈ parabolics R' b, Q ⊆ P) : Fin (C.ambient.n + 1) :=
  C.chamber.symm ⟨hQ.choose, hQ.choose_spec.1⟩

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The height difference family at a face `Q` is the coordinate vector of the height
difference of the pair of the chamber `faceChamber`. -/
theorem faceHeight_differenceHeight {Q : Finset E} (hQ : ∃ P ∈ parabolics R' b, Q ⊆ P)
    (g' : rationalPoints G') (y : rationalPoints G) :
    faceHeight R' b (C.differenceHeight g' y) Q =
      C.coord ((C.pair (C.faceChamber hQ)).heightDifference g' y) := by
  unfold faceHeight
  split_ifs
  unfold differenceHeight
  split_ifs with hP
  · rfl
  · exact absurd hQ.choose_spec.1 hP

/-- The integral `(15)` of Waldspurger 2009, §6.9, for the factor `u_Q` of the term of a face
`Q` in `splitDescentWeight` at `(C.centralizerHeight g', C.differenceHeight g' y)`: given a
parabolic pair `D` for the face (`Q` in `G`, `Q'` in `G'`) whose heights restrict from those of
the chamber `faceChamber`, the integral over `K` is the mass of `K` times `χ(H_{Q'}(g'))`. -/
theorem integral_faceHeight [IsAffineHom G'.X.hom] (hInv : HeightDifferenceInvariantStatement.{u})
    (hG' : IsConnectedReductive G') {Q : Finset E} (hQ : ∃ P ∈ parabolics R' b, Q ⊆ P)
    {j : L ⟶ G} {j' : L' ⟶ G'} (D : ParabolicPair B B' ψ j j') (f : M ⟶ L) (f' : M' ⟶ L')
    (hQh : ∀ x, D.Q.height x =
      ((C.pair (C.faceChamber hQ)).Q.height x).comp (characterRestrict f))
    (hQ' : ∀ g', D.Q'.height g' =
      ((C.pair (C.faceChamber hQ)).Q'.height g').comp (characterRestrict f'))
    (hsq : C.levi ≫ f = f' ≫ D.levi)
    (hcoord : ∀ H : rationalCharacters M →+ ℝ, H.comp (characterRestrict f) = 0 →
      (C.coord H : E) ∈ (faceSpace R' b Q)ᗮ)
    (K : Subgroup (rationalPoints G)) (ho : IsOpen (K : Set (rationalPoints G)))
    (hc : IsCompact (K : Set (rationalPoints G))) (c : rationalPoints D.Q'.P)
    (g' : rationalPoints G') (s t x₁ : rationalPoints G) (hx₁ : x₁ ∈ K)
    (hpos : rationalPoints.map ψ g' * s = t * s * x₁) :
    ∫ x in (K : Set (rationalPoints G)),
        splittingFunction R' b Q
          (faceHeight R' b (C.differenceHeight (rationalPoints.map D.Q'.p c * g') (s * x)) Q)
          ∂(RationalLie.groupHaar B) =
      (RationalLie.groupHaar B).real K •
        D.heightCharacter K (t * s) (faceSplitting R' b Q f C.coord) (D.Q'.height g') := by
  simp_rw [C.faceHeight_differenceHeight hQ]
  exact ParabolicPair.integral_splittingFunction hInv hG' D (C.pair (C.faceChamber hQ)) f f'
    hQh hQ' hsq R' b Q C.coord hcoord K ho hc c g' s t x₁ hx₁ hpos

end CentralizerChambers

end Langlands.Endoscopy.Weighted
