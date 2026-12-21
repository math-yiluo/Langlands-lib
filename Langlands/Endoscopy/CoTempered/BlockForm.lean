import Langlands.Representation.Plancherel.AmbientCharacterFormNaturality

/-! # The Weyl form on a block of diagonal coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel
open Langlands.GroupScheme.RealTorusSpace
namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders

universe u v
variable {F : Type u} [Field F] {A T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {I : Type v} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- A basis in a single Weyl orbit has constant squared length. The
indicated sign changes force distinct coordinates to be orthogonal. -/
theorem ambient_diagonal (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    [Fintype (relativeWeylGroup i)] (hT : IsSplitTorus T.toGrp)
    (e : Module.Basis I ℝ (Vstar T)) (j₀ : I)
    (move : ∀ j, ∃ w, relativeWeylRealCharacterAction i w (e j₀) = e j)
    (sign : ∀ j k, j ≠ k → ∃ w, relativeWeylRealCharacterAction i w (e j) = -e j ∧
      relativeWeylRealCharacterAction i w (e k) = e k) :
    ∃ c : ℝ, 0 < c ∧ ∀ j k, relativeWeylInvariantForm i hT (e j) (e k) =
      if j = k then c else 0 := by
  classical
  refine ⟨_, relativeWeylInvariantForm_pos i hT (e.ne_zero j₀), ?_⟩
  intro j k
  split
  · next h =>
      subst k
      obtain ⟨w, hw⟩ := move j
      rw [← hw, relativeWeylInvariantForm_invariant]
  · next h =>
      obtain ⟨w, hj, hk⟩ := sign j k h
      have he := relativeWeylInvariantForm_invariant i hT w (e j) (e k)
      rw [hj, hk, map_neg, LinearMap.neg_apply] at he
      linarith

/-- For a coordinate cocharacter `y`, the nonzero components `d j` are
the signs of the ambient basis vectors on this block. The size is their
sum of squares. The condition on `d` also allows zero coordinates. -/
theorem block_dual (f : A ⟶ T) (B : LinearMap.BilinForm ℝ (Vstar A))
    (B' : LinearMap.BilinForm ℝ (Vstar T)) (L : Vstar A →ₗ[ℝ] Vstar T)
    (compat : CompatibleCharacterForms f B B' L)
    (e : Module.Basis I ℝ (Vstar T))
    {c : ℝ} (diag : ∀ j k, B' (e j) (e k) = if j = k then c else 0)
    (ω : characterLattice A) (y : cocharacterLattice A) (m : ℝ)
    (d : I → ℝ)
    (coeff : ∀ j, pair A (rationalCharacterRestrictReal (CommGroupScheme.groupHom f) (e j))
      ((1 : ℝ) ⊗ₜ[ℤ] y) = d j)
    (weights : ∀ j, d j ≠ 0 → rationalCharacterRestrictReal (CommGroupScheme.groupHom f) (e j) =
      d j • ((1 : ℝ) ⊗ₜ[ℤ] ω))
    (size : ∑ j, d j * d j = m ∨ (ω = 0 ∧ y = 0))
    (ξ : characterLattice A) :
    m * B ((1 : ℝ) ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] ω) = c * (latticePairing A ξ y : ℝ) := by
  rcases size with size | ⟨rfl, rfl⟩
  · let R := rationalCharacterRestrictReal (CommGroupScheme.groupHom f)
    let z := ∑ j, d j • e j
    have hz : R z = m • ((1 : ℝ) ⊗ₜ[ℤ] ω) := by
      unfold z
      rw [map_sum, ← size, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      by_cases h : d j = 0
      · simp [h]
      · rw [show R (e j) = _ from weights j h, smul_smul]
    have he : B'.flip z = c • ((pair A).flip ((1 : ℝ) ⊗ₜ[ℤ] y)).comp R := by
      apply e.ext
      intro j
      change B' (e j) (∑ k, d k • e k) = c * pair A
        (rationalCharacterRestrictReal (CommGroupScheme.groupHom f) (e j)) ((1 : ℝ) ⊗ₜ[ℤ] y)
      simp [map_sum, map_smul, diag, coeff, mul_comm]
    have hx := LinearMap.congr_fun he (L ((1 : ℝ) ⊗ₜ[ℤ] ξ))
    change B' (L _) z = c * pair A (rationalCharacterRestrictReal
      (CommGroupScheme.groupHom f) (L _)) ((1 : ℝ) ⊗ₜ[ℤ] y) at hx
    rw [compat.1, pair_tmul_tmul, one_mul, one_mul, compat.2] at hx
    unfold R at hz
    rw [hz, map_smul, smul_eq_mul] at hx
    exact hx
  · simp

/-- A signed coordinate basis for the maximal split torus and the block
coordinates for its restriction. Each nonzero coefficient records the
action of a block cocharacter on one ambient coordinate. -/
structure BlockBasis {n : ℕ} (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (f : A ⟶ T) (ω : Fin n → characterLattice A) (y : Fin n → cocharacterLattice A)
    (m : Fin n → ℝ) (I : Type v) [Fintype I] where
  e : Module.Basis I ℝ (Vstar T)
  j₀ : I
  move : ∀ j, ∃ w, relativeWeylRealCharacterAction i w (e j₀) = e j
  sign : ∀ j k, j ≠ k → ∃ w, relativeWeylRealCharacterAction i w (e j) = -e j ∧
    relativeWeylRealCharacterAction i w (e k) = e k
  d : Fin n → I → ℝ
  coeff : ∀ a j, pair A (rationalCharacterRestrictReal (CommGroupScheme.groupHom f) (e j))
    ((1 : ℝ) ⊗ₜ[ℤ] y a) = d a j
  weights : ∀ a j, d a j ≠ 0 →
    rationalCharacterRestrictReal (CommGroupScheme.groupHom f) (e j) = d a j • ((1 : ℝ) ⊗ₜ[ℤ] ω a)
  size : ∀ a, ∑ j, d a j * d a j = m a ∨ (ω a = 0 ∧ y a = 0)

omit [DecidableEq I] in
theorem BlockBasis.dual {n : ℕ} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    [Fintype (relativeWeylGroup i)]
    {f : A ⟶ T} [Mono (CommGroupScheme.groupHom f).hom.hom.left]
    {ω : Fin n → characterLattice A} {y : Fin n → cocharacterLattice A} {m : Fin n → ℝ}
    (D : BlockBasis i f ω y m I) (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus T.toGrp) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, ∀ ξ : characterLattice A,
      m a * weylInducedCharacterForm hA hT f i ((1 : ℝ) ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] ω a) =
        c * (latticePairing A ξ (y a) : ℝ) := by
  classical
  obtain ⟨c, hc, diag⟩ := ambient_diagonal i hT D.e D.j₀ D.move D.sign
  exact ⟨c, hc, fun a => block_dual f _ _ _ (weylInducedCharacterForm_compatible hA hT f i)
    D.e diag (ω a) (y a) (m a) (D.d a) (D.coeff a) (D.weights a) (D.size a)⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
