import Langlands.BaseChange.RelativeRefinementCoordinates
import Langlands.BaseChange.TwistedLeviInductionTensor
import Langlands.Representation.Parabolic.RefinedOppositeJacquetTensor

/-! # Relative twisted Jacquet modules of external tensors -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Parabolic

universe u v z w

section Maps

variable {E : Type v} [Field E] {n : ℕ} {B C : BlockShape n}
  (hCB : C.parabolic E ≤ B.parabolic E)
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (B.Levi E) V} {ρ : Representation ℂ (B.Levi E) W}

/-- An ambient intertwining map induces a map on the relative Jacquet quotient. -/
def relJacquetMap (f : π.IntertwiningMap ρ) :
    (relJacquet hCB π).IntertwiningMap (relJacquet hCB ρ) where
  toLinearMap :=
    Representation.Coinvariants.map _ _
      (Jacquet.restrictMap (Jacquet.restrictMap f (relParabolic E B C))
        (relProjection E B C).ker)
  isIntertwining' m := by
    apply Representation.Coinvariants.hom_ext
    ext x
    change relJacquetMk C ρ (f (π (relLeviSection hCB m) x)) =
      relJacquetMk C ρ (ρ (relLeviSection hCB m) (f x))
    exact congrArg (relJacquetMk C ρ) (f.isIntertwining _ _ _ _)

@[simp]
theorem relJacquetMap_mk (f : π.IntertwiningMap ρ) (x : V) :
    relJacquetMap hCB f (relJacquetMk C π x) = relJacquetMk C ρ (f x) := rfl

/-- An equivalence descends to an equivalence of relative Jacquet modules. -/
def relJacquetCongr (e : π.Equiv ρ) : (relJacquet hCB π).Equiv (relJacquet hCB ρ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap
      (relJacquetMap hCB e.toIntertwiningMap).toLinearMap
      (relJacquetMap hCB e.symm.toIntertwiningMap).toLinearMap
      (by
        apply Representation.Coinvariants.hom_ext
        ext x
        change relJacquetMk C ρ (e (e.symm x)) = relJacquetMk C ρ x
        rw [e.apply_symm_apply])
      (by
        apply Representation.Coinvariants.hom_ext
        ext x
        change relJacquetMk C π (e.symm (e x)) = relJacquetMk C π x
        rw [e.symm_apply_apply]))
    (relJacquetMap hCB e.toIntertwiningMap).isIntertwining'

@[simp]
theorem relJacquetCongr_mk (e : π.Equiv ρ) (x : V) :
    relJacquetCongr hCB e (relJacquetMk C π x) = relJacquetMk C ρ (e x) := rfl

variable {F : Type u} [CommRing F] [Algebra F E] (σ : E ≃ₐ[F] E)

/-- A scalar intertwining relation passes to the descended twisting operators. -/
theorem relJacquetMap_twist_apply
    (f : π.IntertwiningMap ρ)
    (A : π.Equiv (π.comp (leviAut σ B).toMonoidHom))
    (D : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) (c : ℂ)
    (h : ∀ x, f (A x) = c • D (f x)) (x : RelJacquetModule C π) :
    relJacquetMap hCB f (relJacquetSigmaIntertwiner σ hCB A x) =
      c • relJacquetSigmaIntertwiner σ hCB D (relJacquetMap hCB f x) := by
  obtain ⟨y, rfl⟩ := Jacquet.mk_surjective (π.comp (relParabolic E B C).subtype)
    (relProjection E B C).ker x
  change relJacquetMk C ρ (f (A y)) = c • relJacquetMk C ρ (D (f y))
  rw [h, map_smul]

end Maps

section Tensor

variable {E : Type v} [Field E] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (hCB : (B.flatten S).parabolic E ≤ B.parabolic E)
  {V : Fin B.length → Type z} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (V i))

/-- The unnormalized Jacquet actions of the individual factors. -/
abbrev jacquetFactors (i : Fin B.length) :=
  leviCoinvariants (S i) ((π i).comp ((S i).parabolic E).subtype)

private def relJacquetTensorLinearEquiv :
    RelJacquetModule (B.flatten S) (FiniteTensor.external π) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => (S i).JacquetModule (π i)) :=
  (relativeJacquetQuotientEquiv S (FiniteTensor.external π)).trans
    ((RefinedOppositeJacquetTensor.coinvariantsEquiv π
      (fun i => (S i).unipotentSubgroup E)).trans
      (PiTensorProduct.congr fun i => ((S i).jacquetModuleEquiv (π i)).symm))

private theorem relJacquetTensorLinearEquiv_mk (x : ∀ i, V i) :
    relJacquetTensorLinearEquiv B S π
      (relJacquetMk (B.flatten S) (FiniteTensor.external π) (PiTensorProduct.tprod ℂ x)) =
        PiTensorProduct.tprod ℂ (fun i => (S i).jacquetMk (π i) (x i)) := by
  simp only [relJacquetTensorLinearEquiv, LinearEquiv.trans_apply, relativeJacquetQuotientEquiv_mk]
  change PiTensorProduct.congr _
      (RefinedOppositeJacquetTensor.coinvariantsEquiv _ _
        (Jacquet.mk _ _ (PiTensorProduct.tprod ℂ x))) = _
  rw [RefinedOppositeJacquetTensor.coinvariantsEquiv_mk_tprod, PiTensorProduct.congr_tprod]
  simp_rw [← BlockShape.jacquetModuleEquiv_mk, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
/-- The relative unnormalized Jacquet action of an external tensor is the external
tensor of the factor Jacquet actions in the nested Levi coordinates. -/
def relJacquetTensorEquiv :
    (relJacquet hCB (FiniteTensor.external π)).Equiv
      (flattenedLeviTensor B S (jacquetFactors B S π)) :=
  Representation.Equiv.mk (relJacquetTensorLinearEquiv B S π) fun m => by
    apply Representation.Coinvariants.hom_ext
    apply PiTensorProduct.ext
    ext x
    have hm : (relLeviSection hCB m).val =
        fun i => (S i).leviEmbedding E (flattenedLeviProductEquiv E B S m i) :=
      relLeviSection_val_flatten E B S hCB m
    change relJacquetTensorLinearEquiv B S π
        (relJacquet hCB (FiniteTensor.external π) m (relJacquetMk _ _ (PiTensorProduct.tprod ℂ x))) =
      flattenedLeviTensor B S (jacquetFactors B S π) m
        (relJacquetTensorLinearEquiv B S π (relJacquetMk _ _ (PiTensorProduct.tprod ℂ x)))
    rw [relJacquet_mk, FiniteTensor.external_tprod, hm,
      relJacquetTensorLinearEquiv_mk, relJacquetTensorLinearEquiv_mk]
    change PiTensorProduct.tprod ℂ _ =
      FiniteTensor.external (jacquetFactors B S π) (flattenedLeviProductEquiv E B S m)
        (PiTensorProduct.tprod ℂ _)
    rw [FiniteTensor.external_tprod]
    rfl

@[simp]
theorem relJacquetTensorEquiv_mk (x : ∀ i, V i) :
    relJacquetTensorEquiv B S hCB π
      (relJacquetMk (B.flatten S) (FiniteTensor.external π) (PiTensorProduct.tprod ℂ x)) =
        PiTensorProduct.tprod ℂ (fun i => (S i).jacquetMk (π i) (x i)) :=
  relJacquetTensorLinearEquiv_mk B S π x

variable {F : Type u} [CommRing F] [Algebra F E] (σ : E ≃ₐ[F] E)

set_option maxHeartbeats 800000 in
/-- The quotient comparison carries the relative twisting operator to the
external tensor of the descended factor operators. -/
theorem relJacquetTensorEquiv_comm
    (A : ∀ i, SigmaIntertwiner σ (B.size i) (π i)) :
    (relJacquetTensorEquiv B S hCB π).toLinearMap ∘ₗ
        (relJacquetSigmaIntertwiner σ hCB (leviTensorIntertwiner σ B A)).toLinearMap =
      (flattenedLeviTensorIntertwiner σ B S (jacquetFactors B S π)
        (fun i => jacquetSigmaIntertwiner σ (S i) (A i))).toLinearMap ∘ₗ
        (relJacquetTensorEquiv B S hCB π).toLinearMap := by
  apply Representation.Coinvariants.hom_ext
  apply PiTensorProduct.ext
  ext x
  change relJacquetTensorEquiv B S hCB π
      (relJacquetSigmaIntertwiner σ hCB (leviTensorIntertwiner σ B A)
        (relJacquetMk _ _ (PiTensorProduct.tprod ℂ x))) =
    flattenedLeviTensorIntertwiner σ B S (jacquetFactors B S π)
      (fun i => jacquetSigmaIntertwiner σ (S i) (A i))
      (relJacquetTensorEquiv B S hCB π (relJacquetMk _ _ (PiTensorProduct.tprod ℂ x)))
  rw [relJacquetSigmaIntertwiner_mk]
  change relJacquetTensorEquiv B S hCB π
      (relJacquetMk _ _ ((leviTensorIntertwiner σ B A).toLinearEquiv (PiTensorProduct.tprod ℂ x))) = _
  rw [leviTensorIntertwiner_tprod, relJacquetTensorEquiv_mk, relJacquetTensorEquiv_mk,
    flattenedLeviTensorIntertwiner_tprod]
  simp only [jacquetSigmaIntertwiner_mk]
  rfl

end Tensor

end Langlands.BaseChange.TwistedLeviPaleyWiener
