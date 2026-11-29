import Langlands.BaseChange.RelativeCuspidalInduction
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Tensor.ProductFiltration

/-! # Twisted relative induction of an external tensor -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Induction

universe u v z

section Coordinates

variable {F : Type u} [CommRing F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

private theorem reindex_entrywise {a b : ℕ} (h : a = b) (g : GeneralLinear a E) :
    reindex (finCongr h) (entrywiseAut σ a g) =
      entrywiseAut σ b (reindex (finCongr h) g) := by
  subst b
  ext i j
  rfl

/-- Flattening the nested Levi coordinates commutes with entrywise automorphisms. -/
theorem flattenedLeviProductEquiv_leviAut (m : (B.flatten S).Levi E) :
    flattenedLeviProductEquiv E B S (leviAut σ (B.flatten S) m) =
      fun i => leviAut σ (S i) (flattenedLeviProductEquiv E B S m i) := by
  funext i j
  rw [leviAut_apply, flattenedLeviProductEquiv_apply, flattenedLeviProductEquiv_apply,
    leviAut_apply, reindex_entrywise]

/-- Relative projection in the nested Levi coordinates is factorwise projection. -/
theorem relProjection_flattenedLeviProductEquiv (q : relParabolic E B (B.flatten S)) :
    flattenedLeviProductEquiv E B S (relProjection E B (B.flatten S) q) =
      fun i => (S i).leviProjection E (productSubgroupCoordinate
        (fun i => (S i).parabolic E) i
        (MulEquiv.subgroupCongr (relParabolic_eq_refinedParabolic E B S) q)) := by
  have h := congrArg (refinedLeviEquiv E B S).symm
    (relProjection_flattenedLeviEquiv E B S q)
  funext i
  let q' := MulEquiv.subgroupCongr (relParabolic_eq_refinedParabolic E B S) q
  have hcoord : refinedParabolicEval E B S i q' =
      productSubgroupCoordinate (fun i => (S i).parabolic E) i q' :=
    Subtype.ext rfl
  calc
    _ = (S i).leviProjection E (refinedParabolicEval E B S i q') := by
      simpa only [flattenedLeviEquiv, refinedLeviProjection, MulEquiv.trans_apply,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
        MonoidHom.pi_apply] using congrFun h i
    _ = _ := congrArg ((S i).leviProjection E) hcoord

variable {V : Fin B.length → Type z} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ ((S i).Levi E) (V i))

/-- Tensor coefficient on the flattened Levi. -/
abbrev flattenedLeviTensor : Representation ℂ ((B.flatten S).Levi E) (PiTensorProduct ℂ V) :=
  (FiniteTensor.external ρ).comp (flattenedLeviProductEquiv E B S).toMonoidHom

/-- The tensor twisting operator on the coefficient in flattened coordinates. -/
def flattenedLeviTensorIntertwiner
    (A : ∀ i, (ρ i).Equiv ((ρ i).comp (leviAut σ (S i)).toMonoidHom)) :
    (flattenedLeviTensor B S ρ).Equiv
      ((flattenedLeviTensor B S ρ).comp (leviAut σ (B.flatten S)).toMonoidHom) :=
  Representation.Equiv.mk (PiTensorProduct.congr fun i => (A i).toLinearEquiv) fun m => by
    let e := FiniteTensorFiltration.externalCongr A
    have h := e.isIntertwining' (flattenedLeviProductEquiv E B S m)
    change _ = (FiniteTensor.external ρ)
      (flattenedLeviProductEquiv E B S (leviAut σ (B.flatten S) m)) ∘ₗ _
    rw [flattenedLeviProductEquiv_leviAut]
    exact h

@[simp]
theorem flattenedLeviTensorIntertwiner_tprod
    (A : ∀ i, (ρ i).Equiv ((ρ i).comp (leviAut σ (S i)).toMonoidHom)) (w : ∀ i, V i) :
    flattenedLeviTensorIntertwiner σ B S ρ A (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (fun i => A i (w i)) :=
  PiTensorProduct.congr_tprod _ _

end Coordinates

section Induction

variable {F : Type u} [CommRing F] [TopologicalSpace F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  {V : Fin B.length → Type z} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ ((S i).Levi E) (V i))

local notation "P" => (fun i => BlockShape.parabolic (S i) E)
local notation "ξ" => (fun i => MonoidHom.comp (ρ i) (BlockShape.leviProjection (S i) E))
local notation "Ξ" => flattenedLeviTensor B S ρ
local notation "Q" => relParabolic E B (B.flatten S)
local notation "pQ" => relProjection E B (B.flatten S)

omit [TopologicalSpace E] [IsTopologicalRing E] in
private theorem relParabolic_eq_product :
    Q = Subgroup.pi Set.univ P :=
  relParabolic_eq_refinedParabolic E B S

private def tensorCoordinateEquiv :
    Representation.Equiv ((Ξ).comp pQ)
      ((productInducing P ξ).comp
        (MulEquiv.subgroupCongr (relParabolic_eq_product (E := E) B S)).toMonoidHom) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun q => by
    have h := relProjection_flattenedLeviProductEquiv B S q
    apply LinearMap.ext
    intro w
    change (FiniteTensor.external ρ) (flattenedLeviProductEquiv E B S (pQ q)) w = _
    rw [h]
    rfl

variable [∀ i, NonarchimedeanGroup (GeneralLinear (B.size i) E)]
  [∀ i, WeaklyLocallyCompactSpace (GeneralLinear (B.size i) E)]
  [∀ i, CompactSpace (LeftQuotient ((S i).parabolic E))]

private def tensorInducedEquiv :
    (FiniteTensor.external (fun i => smoothInduced (P i) (ξ i))).Equiv
      (smoothInduced Q ((Ξ).comp pQ)) := by
  let e := (finiteProductTensorMap P ξ).ofBijective
    (finiteProductTensorMap_bijective ℂ (Fin B.length) _ P V ξ)
  exact e.trans ((smoothInducedSubgroupCongr Q _ (relParabolic_eq_product (E := E) B S)
    (productInducing P ξ)).symm.trans (smoothInducedEquiv Q (tensorCoordinateEquiv B S ρ).symm))

set_option maxHeartbeats 800000 in
private theorem tensorInducedEquiv_tprod_eval
    (f : ∀ i, SmoothFunctions (P i) (ξ i)) (g : B.Levi E) :
    eval Q ((Ξ).comp pQ) (tensorInducedEquiv B S ρ (PiTensorProduct.tprod ℂ f)) g =
      PiTensorProduct.tprod ℂ (fun i => eval (P i) (ξ i) (f i) (g i)) := by
  let h := relParabolic_eq_product (E := E) B S
  let q := MulEquiv.subgroupCongr h
  let e₀ := (finiteProductTensorMap P ξ).ofBijective
    (finiteProductTensorMap_bijective ℂ (Fin B.length) _ P V ξ)
  let e₁ := smoothInducedSubgroupCongr Q _ h (productInducing P ξ)
  let f₀ := e₀ (PiTensorProduct.tprod ℂ f)
  change eval Q ((Ξ).comp pQ)
    (smoothInducedEquiv Q (tensorCoordinateEquiv B S ρ).symm (e₁.symm f₀)) g = _
  rw [smoothInducedEquiv_eval]
  change eval Q ((productInducing P ξ).comp q.toMonoidHom) (e₁.symm f₀) g = _
  rw [← smoothInducedSubgroupCongr_eval Q _ h (productInducing P ξ), e₁.apply_symm_apply]
  exact finiteProductTensorMap_tprod_eval P ξ f g

set_option maxHeartbeats 800000 in
/-- Relative induction commutes with external tensors and with their twisting
operators, by the pointwise evaluation formula on pure tensors. -/
theorem relativeInduction_tensor_twisted
    (A : ∀ i, (ρ i).Equiv ((ρ i).comp (leviAut σ (S i)).toMonoidHom)) :
    ∃ e : (FiniteTensor.external (fun i => smoothInduced (P i) (ξ i))).Equiv
        (smoothInduced Q ((Ξ).comp pQ)),
      ∀ w, e (leviTensorIntertwiner σ B (fun i =>
        TwistedPaleyWiener.inducedSigmaIntertwiner σ (S i) (ρ i) (A i)) w) =
        relInducedSigmaIntertwiner σ B (B.flatten S) Ξ
          (flattenedLeviTensorIntertwiner σ B S ρ A) (e w) := by
  let e := tensorInducedEquiv B S ρ
  let L := leviTensorIntertwiner σ B (fun i =>
    TwistedPaleyWiener.inducedSigmaIntertwiner σ (S i) (ρ i) (A i))
  let R := relInducedSigmaIntertwiner σ B (B.flatten S) Ξ
    (flattenedLeviTensorIntertwiner σ B S ρ A)
  refine ⟨e, fun w => LinearMap.congr_fun (show e.toLinearMap ∘ₗ L.toLinearMap =
    R.toLinearMap ∘ₗ e.toLinearMap from ?_) w⟩
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  change e (L (PiTensorProduct.tprod ℂ f)) = R (e (PiTensorProduct.tprod ℂ f))
  apply FiniteProductTensorBijective.smoothFunctions_ext
  intro g
  change eval Q ((Ξ).comp pQ) (e (L.toLinearEquiv (PiTensorProduct.tprod ℂ f))) g =
    eval Q ((Ξ).comp pQ) (R (e (PiTensorProduct.tprod ℂ f))) g
  rw [leviTensorIntertwiner_tprod, tensorInducedEquiv_tprod_eval,
    eval_relInducedSigmaIntertwiner, tensorInducedEquiv_tprod_eval,
    flattenedLeviTensorIntertwiner_tprod]
  rfl

end Induction

end Langlands.BaseChange.TwistedLeviPaleyWiener
