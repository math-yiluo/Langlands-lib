import Langlands.Endoscopy.Weighted.WeightFaceIntegral

/-! # The face sum of the weight after a Levi translation of the ambient heights -/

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

local instance weightOffsetPointTop : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance weightOffsetPointGroup : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance weightOffsetPointMeas : MeasurableSpace (rationalPoints G) := borel _
local instance weightOffsetPointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance weightOffsetPointLocal : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

namespace LocalParabolics

variable {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The weight of the vertices is invariant under left translation by the rational points of
the Levi: all vertices move by the same vector. -/
theorem weight_vertex_mul (D : LocalParabolics B i) {V : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]
    (m : rationalPoints M) (g : rationalPoints G) :
    arthurWeight dv (D.vertex π (rationalPoints.map i m * g)) =
      arthurWeight dv (D.vertex π g) := by
  have ht := weightTransport dv dv (LinearEquiv.refl ℝ V) 1 one_pos (by
    rw [one_smul]
    exact Measure.map_id.symm) 1 one_pos (π (-valuationHeight M m)) (D.vertex π g)
  rw [show D.vertex π (rationalPoints.map i m * g) =
      fun a => π (-valuationHeight M m) + D.vertex π g a from
    funext fun a => D.vertex_mul π m g a]
  simpa only [LinearEquiv.refl_apply, one_smul, NNReal.coe_one, one_pow, one_mul] using ht

end LocalParabolics

namespace ParabolicPair

variable {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {j : L ⟶ G} {j' : L' ⟶ G'} (E : ParabolicPair B B' ψ j j')

omit [IsAffineHom G.X.hom] in
/-- The function `χ` at `m` depends only on the heights `H_Q(m x)`. -/
theorem heightCharacter_congr (K : Subgroup (rationalPoints G)) {m m' : rationalPoints G}
    (hm : ∀ x, E.Q.height (m * x) = E.Q.height (m' * x)) {V : Type v} [AddCommGroup V]
    [Module ℝ V] (u : (rationalCharacters L →+ ℝ) → V) (H' : rationalCharacters L' →+ ℝ) :
    E.heightCharacter K m u H' = E.heightCharacter K m' u H' := by
  unfold heightCharacter LocalParabolic.heightMass
  simp only [hm]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Under the invariance of the height difference, left translation by `ψ(c)`, `c ∈ Q'(F)`,
moves all heights for `Q` by the same vector. -/
theorem height_map_parabolic_mul [IsAffineHom G'.X.hom]
    (hInv : HeightDifferenceInvariantStatement.{u}) (hG' : IsConnectedReductive G')
    (c : rationalPoints E.Q'.P) (z : rationalPoints G) :
    E.Q.height (rationalPoints.map ψ (rationalPoints.map E.Q'.p c) * z) =
      E.Q.height z + ((E.Q'.height (rationalPoints.map E.Q'.p c)).comp
        (characterRestrict E.levi) - (E.Q'.height 1).comp (characterRestrict E.levi)) := by
  have h := hInv E hG' c 1 z
  simp only [heightDifference, mul_one, map_one, one_mul] at h
  calc E.Q.height (rationalPoints.map ψ (rationalPoints.map E.Q'.p c) * z)
      = (E.Q.height (rationalPoints.map ψ (rationalPoints.map E.Q'.p c) * z) -
          (E.Q'.height (rationalPoints.map E.Q'.p c)).comp (characterRestrict E.levi)) +
          (E.Q'.height (rationalPoints.map E.Q'.p c)).comp (characterRestrict E.levi) :=
        (sub_add_cancel _ _).symm
    _ = (E.Q.height z - (E.Q'.height 1).comp (characterRestrict E.levi)) +
          (E.Q'.height (rationalPoints.map E.Q'.p c)).comp (characterRestrict E.levi) := by
        rw [h]
    _ = _ := by abel

end ParabolicPair

namespace CentralizerChambers

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {i : M ⟶ G} {i' : M' ⟶ G'} {R' R : Finset E} {b a : Submodule ℝ E}
  (C : CentralizerChambers B B' ψ i i' R' R b a)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- At a chamber, left translation by `m ∈ M(F)` adds the coordinates of `H_M(m)` to the
ambient height. -/
theorem ambientHeight_map_mul_of_mem (m : rationalPoints M) (g : rationalPoints G) {P : Finset E}
    (hP : P ∈ parabolics R' b) :
    C.ambientHeight (rationalPoints.map i m * g) P =
      C.coord (valuationHeight M m) + C.ambientHeight g P := by
  simp only [ambientHeight, hP, dite_true]
  rw [LocalParabolic.height_mul, map_add]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Positivity of the negative ambient heights is invariant under left translation by
`M(F)`. -/
theorem isPositiveOrthogonalSet_ambientHeight_map_mul (m : rationalPoints M)
    (g : rationalPoints G) (hpos : IsPositiveOrthogonalSet R' b (-C.ambientHeight g)) :
    IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map i m * g)) := by
  intro S hS S' hS' v hv
  obtain ⟨r, hr, he⟩ := hpos S hS S' hS' v hv
  refine ⟨r, hr, ?_⟩
  simp only [Pi.neg_apply] at he ⊢
  rw [C.ambientHeight_map_mul_of_mem m g hS, C.ambientHeight_map_mul_of_mem m g hS', ← he]
  abel

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- For the parabolic of a face, left translation by `m ∈ M(F)` adds `H_M(m)`, restricted to
the rational characters of `L`, to the height. -/
theorem FacePair.height_map_mul {Q : Finset E} (D : C.FacePair Q) (m : rationalPoints M)
    (z : rationalPoints G) :
    D.pair.Q.height (rationalPoints.map i m * z) =
      (valuationHeight M m).comp (characterRestrict D.levi) + D.pair.Q.height z := by
  rw [D.height, D.height]
  change ((C.ambient.chart (C.faceChamber D.chamber)).height (rationalPoints.map i m * z)).comp
      (characterRestrict D.levi) = _ +
    ((C.ambient.chart (C.faceChamber D.chamber)).height z).comp (characterRestrict D.levi)
  rw [LocalParabolic.height_mul, AddMonoidHom.add_comp]

/-- For the parabolic of a face, a left translation by `m ∈ M(F)` in the argument of `χ` is
a translation by `H_M(m)`, restricted to the rational characters of `L`, in the argument of
`u`. -/
theorem FacePair.heightCharacter_map_mul {Q : Finset E} (D : C.FacePair Q)
    (K : Subgroup (rationalPoints G)) (m : rationalPoints M) (y : rationalPoints G)
    {V : Type v} [AddCommGroup V] [Module ℝ V] (u : (rationalCharacters D.L →+ ℝ) → V)
    (H' : rationalCharacters D.L' →+ ℝ) :
    D.pair.heightCharacter K (rationalPoints.map i m * y) u H' =
      D.pair.heightCharacter K y
        (fun H => u (H + (valuationHeight M m).comp (characterRestrict D.levi))) H' := by
  set c := (valuationHeight M m).comp (characterRestrict D.levi) with hc
  have hmass : ∀ H, D.pair.Q.heightMass K (rationalPoints.map i m * y) H =
      D.pair.Q.heightMass K y (H - c) := by
    intro H
    unfold LocalParabolic.heightMass
    simp only [mul_assoc, FacePair.height_map_mul C D m, ← hc, eq_sub_iff_add_eq']
  unfold ParabolicPair.heightCharacter
  simp_rw [hmass]
  rw [← finsum_comp_equiv (Equiv.addRight c)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sub_add_eq_add_sub]

/-- Waldspurger's function `χ_Q` of a face with the heights measured from a point `l₀ ∈ M(F)`
(Waldspurger 2009, §6.9, p. 1809): the function `heightCharacter` of the face pair at the
translate `l₀⁻¹ y`, with the splitting function `faceSplitting` of the face in place of `u`. -/
def FacePair.offsetCharacter {Q : Finset E} (D : C.FacePair Q) (K : Subgroup (rationalPoints G))
    (l₀ : rationalPoints M) (y : rationalPoints G) (H' : rationalCharacters D.L' →+ ℝ) : ℂ :=
  D.pair.heightCharacter K (rationalPoints.map i l₀⁻¹ * y) (faceSplitting R' b Q D.levi C.coord) H'

section Volume

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

/-- **The face sum of the weight after a Levi translation** (Waldspurger 2009, §6.9,
formulas (14), (15), (17) and p. 1809). The hypotheses are those of
`integral_weight_vertex_eq_sum_heightCharacter`. For every `l₀ ∈ M(F)`, the integral over `K`
of the weight `v^G_M(ψ(g') s x)` is
`mes(K) ∑_{Q ∈ 𝓕(M)} ∑_{S'} d^Q_{M'}(M, S') v^{S'}_{M'}(g') χ_Q(H_{Q'}(h_Q))`, where now `χ_Q`
is `offsetCharacter` of `D_Q` at `t_Q s` measured from `l₀`. The weight does not change when
all ambient heights move by `-H_M(l₀)`, and the factorization `ψ(h_Q) s = t_Q s k_Q` is
unchanged. -/
theorem integral_weight_vertex_eq_sum_heightCharacter_offset [IsAffineHom G'.X.hom]
    (hS : SplittingAtZeroStatement.{w}) (hInv : HeightDifferenceInvariantStatement.{u})
    (hG' : IsConnectedReductive G') (hR' : IsRootSet R')
    (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hRR' : R ⊆ R')
    (hba : b ≤ a) (K : Subgroup (rationalPoints G)) (ho : IsOpen (K : Set (rationalPoints G)))
    (hc : IsCompact (K : Set (rationalPoints G))) (l₀ : rationalPoints M)
    (g' : rationalPoints G') (s : rationalPoints G)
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
          (D Q).offsetCharacter C K l₀ (t Q * s) ((D Q).pair.Q'.height (h Q)) := by
  unfold FacePair.offsetCharacter
  obtain ⟨w, hw⟩ : ∃ w, rationalPoints.map i l₀⁻¹ = w := ⟨_, rfl⟩
  rw [hw]
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, (rationalPoints.map ψ g')⁻¹ * w * rationalPoints.map ψ g' * s = s₁ :=
    ⟨_, rfl⟩
  have hmul : ∀ x, rationalPoints.map ψ g' * (s₁ * x) = w * (rationalPoints.map ψ g' * (s * x)) :=
    fun x => by rw [← hs₁]; group
  have hint : ∀ x, (arthurWeight volume
      (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ) =
      arthurWeight volume (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s₁ * x))) :=
    fun x => by rw [hmul x, ← hw, LocalParabolics.weight_vertex_mul]
  have hpos₁ : ∀ x ∈ K,
      IsPositiveOrthogonalSet R' b (-C.ambientHeight (rationalPoints.map ψ g' * (s₁ * x))) :=
    fun x hx => by
      rw [hmul x, ← hw]
      exact C.isPositiveOrthogonalSet_ambientHeight_map_mul l₀⁻¹ _ (hpos x hx)
  obtain ⟨q, hq⟩ : ∃ q : faces R' b → rationalPoints G,
      ∀ Q, rationalPoints.map ψ (rationalPoints.map (D Q).pair.Q'.p (c Q)) = q Q :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : faces R' b → rationalPoints G,
      ∀ Q, (q Q)⁻¹ * w * q Q * t Q * s * s₁⁻¹ = t' Q := ⟨_, fun _ => rfl⟩
  have hpos₁' : ∀ Q, rationalPoints.map ψ (h Q) * s₁ = t' Q * s₁ * k Q := by
    intro Q
    have hg : rationalPoints.map ψ g' = q Q * rationalPoints.map ψ (h Q) := by
      rw [← hq Q]
      conv_lhs => rw [hfac Q]
      rw [map_mul]
    have htQ : t Q = rationalPoints.map ψ (h Q) * s * (k Q)⁻¹ * s⁻¹ := by
      rw [hpos' Q]
      group
    rw [← ht' Q, ← hs₁, hg, htQ]
    group
  simp_rw [hint]
  rw [C.integral_weight_vertex_eq_sum_heightCharacter hS hInv hG' hR' hb hR ha hRR' hba K ho hc
    g' s₁ hpos₁ hH' hH hξ D c h hfac t' k hk hpos₁']
  refine congrArg _ (Finset.sum_congr rfl fun Q _ => congrArg _ ?_)
  refine (D Q).pair.heightCharacter_congr K (fun x => ?_) _ _
  have hδ : ∀ z, (D Q).pair.Q.height (q Q * z) = (D Q).pair.Q.height z +
      (((D Q).pair.Q'.height (rationalPoints.map (D Q).pair.Q'.p (c Q))).comp
        (characterRestrict (D Q).pair.levi) -
        ((D Q).pair.Q'.height 1).comp (characterRestrict (D Q).pair.levi)) := fun z => by
    rw [← hq Q]
    exact (D Q).pair.height_map_parabolic_mul hInv hG' (c Q) z
  have hcw : ∀ z, (D Q).pair.Q.height (w * z) =
      (valuationHeight M l₀⁻¹).comp (characterRestrict (D Q).levi) + (D Q).pair.Q.height z :=
    fun z => by
      rw [← hw]
      exact FacePair.height_map_mul C (D Q) l₀⁻¹ z
  have e1 : t' Q * s₁ * x = (q Q)⁻¹ * (w * (q Q * (t Q * s * x))) := by
    rw [← ht' Q]
    group
  have e2 : w * (t Q * s) * x = w * (t Q * s * x) := by group
  have hz := hδ ((q Q)⁻¹ * (w * (q Q * (t Q * s * x))))
  rw [mul_inv_cancel_left, hcw, hδ, ← e1] at hz
  rw [e2, hcw, ← add_left_inj (((D Q).pair.Q'.height (rationalPoints.map (D Q).pair.Q'.p
    (c Q))).comp (characterRestrict (D Q).pair.levi) -
    ((D Q).pair.Q'.height 1).comp (characterRestrict (D Q).pair.levi)), ← hz]
  abel

end Volume

end CentralizerChambers

end Langlands.Endoscopy.Weighted
