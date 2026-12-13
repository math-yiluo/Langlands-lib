import Langlands.BaseChange.Unitary.SimilitudeGeometricIntertwiner
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Simultaneous geometric conjugacy in affine coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.GroupScheme Langlands.Shimura
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (K : Type) [Field K] [Algebra k K]

local notation "H" => AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)

/-- Put the coefficient field on the left in the Weil adjunction. -/
def similitudeWeilCoordinates : (H).affinePoints (CommAlgCat.of k K) ≃*
    G.affinePoints (CommAlgCat.of k (K ⊗[k] L)) := by
  let a := Algebra.TensorProduct.comm k L K
  let f := CommAlgCat.ofHom a.toAlgHom
  let g := CommAlgCat.ofHom a.symm.toAlgHom
  refine (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k K)).trans
    { toFun := G.affinePointMap f
      invFun := G.affinePointMap g
      left_inv := ?_
      right_inv := ?_
      map_mul' := map_mul _ }
  · intro p
    have h : f ≫ g = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext a.symm_apply_apply)
    change ((G.affinePointMap g).comp (G.affinePointMap f)) p = p
    rw [← affinePointMap_comp, h, affinePointMap_id]
    rfl
  · intro p
    have h : g ≫ f = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext a.apply_symm_apply)
    change ((G.affinePointMap f).comp (G.affinePointMap g)) p = p
    rw [← affinePointMap_comp, h, affinePointMap_id]
    rfl

variable {K} {Ω : Type} [Field Ω] [Algebra k Ω]

theorem similitudeWeilCoordinates_map (a : K →ₐ[k] Ω) (x : (H).affinePoints (CommAlgCat.of k K)) :
    similitudeWeilCoordinates L G Ω ((H).affinePointMap (CommAlgCat.ofHom a) x) =
    G.affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id k L)))
      (similitudeWeilCoordinates L G K x) := by
  let b := (Algebra.TensorProduct.lTensor (S := L) L a).restrictScalars k
  have hmap : AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k Ω)
        ((H).affinePointMap (CommAlgCat.ofHom a) x) =
      G.affinePointMap (CommAlgCat.ofHom b)
        (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k K) x) := by
    let e := affinePointsBaseChangeMulEquiv k L (L ⊗[k] Ω) G
    apply e.injective
    change e (e.symm _) = e _
    rw [MulEquiv.apply_symm_apply]
    change _ = affinePointsBaseChangeMulEquiv k L (L ⊗[k] Ω) G _
    rw [← affinePointsBaseChangeMulEquiv_naturality]
    have h := AffineWeil.pointsEquiv_naturality k L (AffineWeil.unitBaseChange k L G) a x
    simpa only [AffineWeil.unitGroundPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
      using! h
  let s := (Algebra.TensorProduct.comm k L K).toAlgHom
  let t := (Algebra.TensorProduct.comm k L Ω).toAlgHom
  let c := Algebra.TensorProduct.map a (AlgHom.id k L)
  let z := AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k K) x
  change Lie.affineMap G t (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k Ω)
    ((H).affinePointMap (CommAlgCat.ofHom a) x)) = Lie.affineMap G c (Lie.affineMap G s z)
  rw [hmap]
  change Lie.affineMap G t (Lie.affineMap G b z) = _
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  have he : t.comp b = c.comp s := by
    ext x <;> rfl
  rw [he]

/-- Transport all the intertwining equations through a point equivalence. -/
theorem exists_intertwiner_map_iff {X Y idx : Type*} [Group X] [Group Y]
    (e : X ≃* Y) (x y : idx → X) :
    (∃ c : X, ∀ i, c * x i = y i * c) ↔
    ∃ c : Y, ∀ i, c * e (x i) = e (y i) * c := by
  refine ⟨fun ⟨c, h⟩ => ⟨e c, fun i => ?_⟩, fun ⟨c, h⟩ => ⟨e.symm c, fun i => ?_⟩⟩
  · rw [← map_mul, ← map_mul, h]
  · apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, h]

variable {M B : Type} [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] [FiniteDimensional k B]
  (s : SecondKindInvolution k M B) {d : ℕ} (b : Module.Basis (Fin d) k B)
  {idx : Type*}

local notation "σ" => s.involution
local notation "G₀" => globalSimilitudeGroup b σ
local notation "G₁" => restrictedSimilitudeGroup b σ L
local notation "χ" A:max => AlgebraInvolution.SchemeModel.affinePointsEquiv b σ (CommAlgCat.of k A)
local notation "Ω₀" => AlgebraicClosure K
local notation "inc" => AlgHom.restrictScalars k (Algebra.ofId K (AlgebraicClosure K))

theorem exists_baseAffineIntertwiner_iff (x y : idx → (G₀).affinePoints (CommAlgCat.of k K)) :
    (∃ c, ∀ i, c * geometricPointMap G₀ (x i) = geometricPointMap G₀ (y i) * c) ↔
    ∃ u : (K ⊗[k] B)ˣ, ∀ i,
      AlgebraInvolution.Points.multiplier σ K ((χ K) (x i)) =
        AlgebraInvolution.Points.multiplier σ K ((χ K) (y i)) ∧
      u * ((σ).baseChange K).underlyingUnit ((χ K) (x i)) =
        ((σ).baseChange K).underlyingUnit ((χ K) (y i)) * u := by
  have hn (z : (G₀).affinePoints (CommAlgCat.of k K)) :
      (χ Ω₀) (geometricPointMap G₀ z) = (σ).pointsMap inc ((χ K) z) :=
    AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality b σ (CommAlgCat.ofHom inc) z
  rw [exists_intertwiner_map_iff (χ Ω₀)]
  simp only [hn]
  exact exists_geometricIntertwiner_iff s ((Algebra.TensorProduct.rid K Ω₀ Ω₀).restrictScalars k)
    inc (fun a => by simp [Algebra.smul_def]) (fun i => (χ K) (x i)) (fun i => (χ K) (y i))

local notation "S₁" => (K ⊗[k] L)
local notation "T₁" => (Ω₀ ⊗[k] L)
local notation "χ₁" => MulEquiv.trans (similitudeWeilCoordinates L G₀ K) (χ S₁)

theorem exists_upperAffineIntertwiner_iff (x y : idx → (G₁).affinePoints (CommAlgCat.of k K)) :
    (∃ c, ∀ i, c * geometricPointMap G₁ (x i) = geometricPointMap G₁ (y i) * c) ↔
    ∃ u : (S₁ ⊗[k] B)ˣ, ∀ i,
      AlgebraInvolution.Points.multiplier σ S₁ ((χ₁) (x i)) =
        AlgebraInvolution.Points.multiplier σ S₁ ((χ₁) (y i)) ∧
      u * ((σ).baseChange S₁).underlyingUnit ((χ₁) (x i)) =
        ((σ).baseChange S₁).underlyingUnit ((χ₁) (y i)) * u := by
  let e := (Algebra.TensorProduct.cancelBaseChange k K Ω₀ Ω₀ L).restrictScalars k
  let f := Algebra.TensorProduct.map inc (AlgHom.id k L)
  have he (a : S₁) : e ((1 : Ω₀) ⊗ₜ[K] a) = f a := by
    induction a using TensorProduct.inductionOn with
    | tmul a b => simp [e, f, Algebra.smul_def]
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, map_add]
  have hn (z : (G₁).affinePoints (CommAlgCat.of k K)) :
      ((similitudeWeilCoordinates L G₀ Ω₀).trans (χ T₁)) (geometricPointMap G₁ z) =
        (σ).pointsMap f ((χ₁) z) := by
    rw [MulEquiv.trans_apply, geometricPointMap, similitudeWeilCoordinates_map]
    exact AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality b σ (CommAlgCat.ofHom f)
      (similitudeWeilCoordinates L G₀ K z)
  rw [exists_intertwiner_map_iff ((similitudeWeilCoordinates L G₀ Ω₀).trans (χ T₁))]
  simp only [hn]
  exact exists_geometricIntertwiner_iff s e f he (fun i => (χ₁) (x i)) (fun i => (χ₁) (y i))

end Langlands.BaseChange.Unitary
