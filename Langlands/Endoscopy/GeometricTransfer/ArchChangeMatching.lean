import Langlands.Endoscopy.GeometricTransfer.ArchStableCovariance
import Langlands.Endoscopy.GeometricTransfer.ArchSupport

/-! # Archimedean transfer under rescaling and changes of representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

variable [IsAffine H.X.left] [IsAffine J.X.left] (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : StableConverges S W) (T U : ∀ p : Regular φ, StableRepresentatives φ p)

/-- Express the same transfer with a new stable transversal and a common multiplier
on all nonzero factor values. -/
def factorChange (hs : S.Coherent) (a : ℂˣ) : SI S W k T ≃L[ℂ] SI S W k U :=
  (changeRepresentatives S W k T U hs).trans (ContinuousLinearEquiv.smulLeft a)

variable (hs : S.Coherent) (a : ℂˣ)

theorem factorChange_proj (g : (aux S W).tests) :
    factorChange S W k T U hs a ((stableSpace S W k T).proj g) =
      (a : ℂ) • (stableSpace S W k U).proj g := rfl

theorem factorChange_eval (x : SI S W k T) (δ : Regular φ) :
    (stableSpace S W k U).tests.eval δ (factorChange S W k T U hs a x) =
      (a : ℂ) * (stableSpace S W k T).tests.eval δ x := by
  change (stableSpace S W k U).tests.eval δ
    ((a : ℂ) • changeRepresentatives S W k T U hs x) = _
  rw [map_smul, smul_eq_mul, changeRepresentatives_eval]

theorem factorChange_supported (O : Set (rationalPoints H)) (δ : SI S W k U →L[ℂ] ℂ) :
    δ.comp (factorChange S W k T U hs a).toContinuousLinearMap ∈ stableOver S W k T O ↔
      δ ∈ stableOver S W k U O := by
  constructor
  · intro h g hg
    have hz : δ ((a : ℂ) • (stableSpace S W k U).proj g) = 0 := h g hg
    rw [map_smul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left a.ne_zero
  · intro h g hg
    change δ ((a : ℂ) • (stableSpace S W k U).proj g) = 0
    rw [map_smul, h g hg, smul_zero]

/-- Transposition on stable distributions with prescribed semisimple support. -/
def factorChangeDual (O : Set (rationalPoints H)) (h : S.Coherent) (z : ℂˣ) :
    stableOver S W k U O ≃ₗ[ℂ] stableOver S W k T O where
  toFun δ := ⟨δ.val.comp (factorChange S W k T U h z).toContinuousLinearMap,
    (factorChange_supported S W k T U h z O δ.val).mpr δ.property⟩
  invFun δ := ⟨δ.val.comp (factorChange S W k U T h z⁻¹).toContinuousLinearMap,
    (factorChange_supported S W k U T h z⁻¹ O δ.val).mpr δ.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv δ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨g, rfl⟩ := (stableSpace S W k U).proj_surjective x
    change (aux S W).tests at g
    change δ.val (factorChange S W k T U h z
      (factorChange S W k U T h z⁻¹ ((stableSpace S W k U).proj g))) = _
    rw [factorChange_proj, map_smul, factorChange_proj, smul_smul, Units.inv_mul, one_smul]
  right_inv δ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨g, rfl⟩ := (stableSpace S W k T).proj_surjective x
    change (aux S W).tests at g
    change δ.val (factorChange S W k U T h z⁻¹
      (factorChange S W k T U h z ((stableSpace S W k T).proj g))) = _
    rw [factorChange_proj, map_smul, factorChange_proj, smul_smul, Units.mul_inv, one_smul]

variable [IsAffine G.X.left] (N : NormData α θ) (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (h : SourceConverges D V)
  (R R' : ∀ δ : N.rows E, N.Representatives E δ.val)
  (b b' : N.Pairs E → ℂˣ)

theorem row_change (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
    (ha : ∀ z, b' z = a * b z) (δ : N.rows E)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (matching N D M S V W h k R' U b').row δ f =
      (a : ℂ) * (matching N D M S V W h k R T b).row δ f := by
  rw [← row_independent D V N S b M W h k R R' T hb hd δ]
  rw [row_raw, row_raw, mul_left_comm (a : ℂ), Finset.mul_sum (a := (a : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold NormData.extend
  split
  · rw [ha, Units.val_mul, mul_assoc]
  · simp

theorem change_isTransfer (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
    (ha : ∀ z, b' z = a * b z) (L : I D M V h →ₗ[ℂ] SI S W k T)
    (hl : (matching N D M S V W h k R T b).IsTransfer L) :
    (matching N D M S V W h k R' U b').IsTransfer
      ((factorChange S W k T U hd.target a).toLinearEquiv.toLinearMap.comp L) := by
  intro f δ
  exact (factorChange_eval S W k T U hd.target a (L _) δ.val).trans
    ((congrArg ((a : ℂ) * ·) (hl f δ)).trans
      (row_change S W k T U a N D M V h R R' b b' hb hd ha δ f).symm)

/-- Identification of the two transfers needs determination in just the new coordinates. -/
theorem transfer_change (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
    (ha : ∀ z, b' z = a * b z) (L : I D M V h →ₗ[ℂ] SI S W k T)
    (L' : I D M V h →ₗ[ℂ] SI S W k U) (hl : (matching N D M S V W h k R T b).IsTransfer L)
    (hl' : (matching N D M S V W h k R' U b').IsTransfer L')
    (hr : (matching N D M S V W h k R' U b').Determines) (x : I D M V h) :
    L' x = factorChange S W k T U hd.target a (L x) := by
  obtain ⟨f, rfl⟩ := (invariant D M V h).proj_surjective x
  exact hr.eq_of_eval_eq fun δ => (hl' f δ).trans
    (change_isTransfer S W k T U a N D M V h R R' b b' hb hd ha L hl f δ).symm

theorem transpose_change (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
    (ha : ∀ z, b' z = a * b z) (L : I D M V h →L[ℂ] SI S W k T)
    (L' : I D M V h →L[ℂ] SI S W k U)
    (hl : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
    (hl' : (matching N D M S V W h k R' U b').IsTransfer L'.toLinearMap)
    (hr : (matching N D M S V W h k R' U b').Determines)
    (O : Set (rationalPoints H)) (δ : stableOver S W k U O) :
    δ.val.comp L' = (factorChangeDual S W k T U O hd.target a δ).val.comp L := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg δ.val
    (transfer_change S W k T U a N D M V h R R' b b' hb hd ha _ _ hl hl' hr x)

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
