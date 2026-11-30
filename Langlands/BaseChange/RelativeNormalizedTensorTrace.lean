import Langlands.BaseChange.TwistedLeviInductionTensor
import Langlands.BaseChange.TwistedCharacter.UnramifiedTraceFamily
import Langlands.Representation.Parabolic.RefinedInductionTensorNormalization
import Langlands.LocalField.PadicBridge

/-! # Normalized relative induction and tensor twisted traces -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Induction MeasureTheory HarmonicAnalysis

universe u v z

section OneBlock

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [TopologicalSpace E] [ValuativeRel E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
  {r : ℕ} (R : BlockShape r) {W : Fin R.length → Type z}
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
  (π : ∀ j, Representation ℂ (GeneralLinear (R.size j) E) (W j))

local notation "T₀" => LocalFieldData.ofInstances E
local notation "Ξ" => twist (LocalFieldData.leviHalfModulus T₀ R) (R.blockTensor π)
local notation "ξ" => MonoidHom.comp Ξ (R.leviProjection E)

private def halfTwistInductionEquiv :
    ((T₀).normalizedProductInduced R π).Equiv (smoothInduced (R.parabolic E) ξ) :=
  smoothInducedEquiv (R.parabolic E)
    (Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun q => by
      apply LinearMap.ext
      intro x
      rfl)

private theorem halfTwistInductionEquiv_twisted (σ : E ≃ₐ[F] E)
    (A : ∀ j, SigmaIntertwiner σ (R.size j) (π j)) :
    let U := twistTwistedIntertwiner (leviAut σ R) ((T₀).leviHalfModulus R)
      (leviHalfModulus_leviAut σ R) (leviTensorIntertwiner σ R A)
    ∀ f, halfTwistInductionEquiv R π (inducedSigmaIntertwiner σ R A f) =
      TwistedPaleyWiener.inducedSigmaIntertwiner σ R Ξ U (halfTwistInductionEquiv R π f) := by
  intro U f
  apply FiniteProductTensorBijective.smoothFunctions_ext
  intro g
  rfl

end OneBlock

private theorem leviTensorIntertwiner_externalCongr
    {F : Type u} [CommRing F] {E : Type v} [CommRing E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n)
    {V W : Fin B.length → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (V i)}
    {τ : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i)}
    (e : ∀ i, (ρ i).Equiv (τ i)) (A : ∀ i, SigmaIntertwiner σ (B.size i) (ρ i))
    (U : ∀ i, SigmaIntertwiner σ (B.size i) (τ i))
    (he : ∀ i x, e i (A i x) = U i (e i x)) (w : PiTensorProduct ℂ V) :
    FiniteTensorFiltration.externalCongr e (leviTensorIntertwiner σ B A w) =
      leviTensorIntertwiner σ B U (FiniteTensorFiltration.externalCongr e w) := by
  let N := FiniteTensorFiltration.externalCongr e
  refine LinearMap.congr_fun (show
    N.toLinearMap ∘ₗ (leviTensorIntertwiner σ B A).toLinearMap =
      (leviTensorIntertwiner σ B U).toLinearMap ∘ₗ N.toLinearMap from ?_) w
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change PiTensorProduct.congr (fun i => (e i).toLinearEquiv)
      (PiTensorProduct.congr (fun i => (A i).toLinearEquiv) (PiTensorProduct.tprod ℂ x)) =
    PiTensorProduct.congr (fun i => (U i).toLinearEquiv)
      (PiTensorProduct.congr (fun i => (e i).toLinearEquiv) (PiTensorProduct.tprod ℂ x))
  simp only [PiTensorProduct.congr_tprod]
  congr 1
  funext i
  exact he i (x i)

section Generic

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [TopologicalSpace E] [ValuativeRel E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  {W : (i : Fin B.length) → Fin (S i).length → Type z}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module ℂ (W i j)]
  (π : ∀ i j, Representation ℂ (GeneralLinear ((S i).size j) E) (W i j))
  (χ : (B.flatten S).Levi E →* ℂˣ)

local notation "T₀" => LocalFieldData.ofInstances E

/-- A character given by the product formula twists the flattened tensor of
the inner block tensors exactly as the inner half moduli do. -/
private theorem flattenedLeviTensor_halfTwist
    (hχ : ∀ m, χ m = ∏ i, LocalFieldData.leviHalfModulus T₀ (S i)
      (flattenedLeviProductEquiv E B S m i))
    (m : (B.flatten S).Levi E) :
    flattenedLeviTensor B S (fun i => twist (LocalFieldData.leviHalfModulus T₀ (S i))
        ((S i).blockTensor (π i))) m =
      twist χ (flattenedLeviTensor B S (fun i => (S i).blockTensor (π i))) m := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change FiniteTensor.external (fun i => twist (LocalFieldData.leviHalfModulus T₀ (S i))
      ((S i).blockTensor (π i))) _ (PiTensorProduct.tprod ℂ x) =
    (χ m : ℂ) • FiniteTensor.external (fun i => (S i).blockTensor (π i)) _
      (PiTensorProduct.tprod ℂ x)
  rw [FiniteTensor.external_tprod, FiniteTensor.external_tprod]
  change (PiTensorProduct.tprod ℂ) (fun i =>
      (LocalFieldData.leviHalfModulus T₀ (S i) (flattenedLeviProductEquiv E B S m i) : ℂ) •
        (S i).blockTensor (π i) (flattenedLeviProductEquiv E B S m i) (x i)) = _
  rw [(PiTensorProduct.tprod ℂ).map_smul_univ, hχ, Units.coe_prod]
  rfl

variable {V : Type z} [AddCommGroup V] [Module ℂ V]

/-- The coefficient comparison: the inflated flattened tensor of the half-twisted
inner tensors is the inflated twist of `ρ` by `χ`. -/
private def halfTwistCoefficientEquiv
    (hχ : ∀ m, χ m = ∏ i, LocalFieldData.leviHalfModulus T₀ (S i)
      (flattenedLeviProductEquiv E B S m i))
    (ρ : Representation ℂ ((B.flatten S).Levi E) V)
    (e : ρ.Equiv (flattenedLeviTensor B S (fun i => (S i).blockTensor (π i)))) :
    Representation.Equiv
      ((flattenedLeviTensor B S (fun i => twist (LocalFieldData.leviHalfModulus T₀ (S i))
        ((S i).blockTensor (π i)))).comp (relProjection E B (B.flatten S)))
      ((twist χ ρ).comp (relProjection E B (B.flatten S))) :=
  Representation.Equiv.mk e.symm.toLinearEquiv fun q => by
    apply LinearMap.ext
    intro x
    change e.symm (flattenedLeviTensor B S (fun i => twist
        (LocalFieldData.leviHalfModulus T₀ (S i)) ((S i).blockTensor (π i)))
        (relProjection E B (B.flatten S) q) x) =
      (χ (relProjection E B (B.flatten S) q) : ℂ) •
        ρ (relProjection E B (B.flatten S) q) (e.symm x)
    rw [flattenedLeviTensor_halfTwist B S π χ hχ]
    change e.symm ((χ (relProjection E B (B.flatten S) q) : ℂ) •
      flattenedLeviTensor B S (fun i => (S i).blockTensor (π i))
        (relProjection E B (B.flatten S) q) x) = _
    rw [map_smul]
    exact congrArg (fun y => (χ (relProjection E B (B.flatten S) q) : ℂ) • y)
      (LinearMap.congr_fun (e.symm.isIntertwining' (relProjection E B (B.flatten S) q)) x)

private theorem halfTwistCoefficientEquiv_apply
    (hχ : ∀ m, χ m = ∏ i, LocalFieldData.leviHalfModulus T₀ (S i)
      (flattenedLeviProductEquiv E B S m i))
    (ρ : Representation ℂ ((B.flatten S).Levi E) V)
    (e : ρ.Equiv (flattenedLeviTensor B S (fun i => (S i).blockTensor (π i))))
    (y : PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (W i))) :
    halfTwistCoefficientEquiv B S π χ hχ ρ e y = e.symm y := rfl

/-- The underlying linear map of the flattened tensor twisting operator does not
see the half-modulus twists of the inner coefficients. -/
private theorem flattenedLeviTensorIntertwiner_halfTwist (σ : E ≃ₐ[F] E)
    (A : ∀ i j, SigmaIntertwiner σ ((S i).size j) (π i j))
    (y : PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (W i))) :
    flattenedLeviTensorIntertwiner σ B S
        (fun i => twist (LocalFieldData.leviHalfModulus T₀ (S i)) ((S i).blockTensor (π i)))
        (fun i => twistTwistedIntertwiner (leviAut σ (S i))
          (LocalFieldData.leviHalfModulus T₀ (S i)) (leviHalfModulus_leviAut σ (S i))
          (leviTensorIntertwiner σ (S i) (A i))) y =
      flattenedLeviTensorIntertwiner σ B S (fun i => (S i).blockTensor (π i))
        (fun i => leviTensorIntertwiner σ (S i) (A i)) y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, map_smul, flattenedLeviTensorIntertwiner_tprod,
      flattenedLeviTensorIntertwiner_tprod]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

set_option maxHeartbeats 600000 in
/-- The normalization of relative induction commutes with tensor induction for
any normalizing character given by the product of the inner half moduli. A
scalar relating the coefficient twisting operators is retained by the induced
operators. -/
theorem relativeNormalizedInduction_tensor_twisted_of_prod
    (hχ : ∀ m, χ m = ∏ i, LocalFieldData.leviHalfModulus T₀ (S i)
      (flattenedLeviProductEquiv E B S m i))
    (ρ : Representation ℂ ((B.flatten S).Levi E) V) (σ : E ≃ₐ[F] E)
    (b : (twist χ ρ).Equiv ((twist χ ρ).comp (leviAut σ (B.flatten S)).toMonoidHom))
    (a : ℂ) (A : ∀ i j, SigmaIntertwiner σ ((S i).size j) (π i j))
    (e : ρ.Equiv (flattenedLeviTensor B S (fun i => (S i).blockTensor (π i))))
    (he : ∀ x, e (b x) = a • flattenedLeviTensorIntertwiner σ B S
      (fun i => (S i).blockTensor (π i)) (fun i => leviTensorIntertwiner σ (S i) (A i)) (e x)) :
    ∃ J : (FiniteTensor.external (fun i =>
        LocalFieldData.normalizedProductInduced T₀ (S i) (π i))).Equiv
        (smoothInduced (relParabolic E B (B.flatten S))
          ((twist χ ρ).comp (relProjection E B (B.flatten S)))),
      ∀ w, relInducedSigmaIntertwiner σ B (B.flatten S) (twist χ ρ) b (J w) =
        a • J (leviTensorIntertwiner σ B (fun i => inducedSigmaIntertwiner σ (S i) (A i)) w) := by
  classical
  let X (i : Fin B.length) :=
    twist (LocalFieldData.leviHalfModulus T₀ (S i)) ((S i).blockTensor (π i))
  let U (i : Fin B.length) :=
    twistTwistedIntertwiner (leviAut σ (S i)) (LocalFieldData.leviHalfModulus T₀ (S i))
      (leviHalfModulus_leviAut σ (S i)) (leviTensorIntertwiner σ (S i) (A i))
  let Aₛ (i : Fin B.length) := inducedSigmaIntertwiner σ (S i) (A i)
  let Uₛ (i : Fin B.length) := TwistedPaleyWiener.inducedSigmaIntertwiner σ (S i) (X i) (U i)
  let N := FiniteTensorFiltration.externalCongr (fun i => halfTwistInductionEquiv (S i) (π i))
  have hN (w : _) : N (leviTensorIntertwiner σ B Aₛ w) =
      leviTensorIntertwiner σ B Uₛ (N w) :=
    leviTensorIntertwiner_externalCongr σ B (fun i => halfTwistInductionEquiv (S i) (π i)) Aₛ Uₛ
      (fun i => halfTwistInductionEquiv_twisted (S i) (π i) σ (A i)) w
  let _ : ∀ i : Fin B.length, NonarchimedeanGroup (GeneralLinear (B.size i) E) :=
    fun i => LocalFieldTopology.generalLinear_nonarchimedean E (B.size i)
  let _ : ∀ i : Fin B.length, LocallyCompactSpace (GeneralLinear (B.size i) E) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size i)
  let _ : ∀ i : Fin B.length, CompactSpace (LeftQuotient ((S i).parabolic E)) :=
    fun i => AllField.Parabolic.parabolicQuotientCompact E T₀ (S i)
  obtain ⟨I, hI⟩ := relativeInduction_tensor_twisted σ B S X U
  let J := smoothInducedEquiv (relParabolic E B (B.flatten S))
    (halfTwistCoefficientEquiv B S π χ hχ ρ e)
  refine ⟨N.trans (I.trans J), fun w => ?_⟩
  change relInducedSigmaIntertwiner σ B (B.flatten S) (twist χ ρ) b (J (I (N w))) =
    a • J (I (N (leviTensorIntertwiner σ B Aₛ w)))
  rw [hN, hI]
  apply FiniteProductTensorBijective.smoothFunctions_ext
  intro g
  rw [eval_relInducedSigmaIntertwiner, smoothInducedEquiv_eval]
  change _ = a • eval (relParabolic E B (B.flatten S)) _
    (J (relInducedSigmaIntertwiner σ B (B.flatten S) (flattenedLeviTensor B S X)
      (flattenedLeviTensorIntertwiner σ B S X U) (I (N w)))) g
  rw [smoothInducedEquiv_eval, eval_relInducedSigmaIntertwiner,
    halfTwistCoefficientEquiv_apply, halfTwistCoefficientEquiv_apply,
    flattenedLeviTensorIntertwiner_halfTwist]
  generalize eval (relParabolic E B (B.flatten S))
    ((flattenedLeviTensor B S X).comp (relProjection E B (B.flatten S))) (I (N w))
    ((leviAut σ B).symm g) = y
  apply e.injective
  change e (b (e.symm y)) = e (a • e.symm (flattenedLeviTensorIntertwiner σ B S
    (fun i => (S i).blockTensor (π i)) (fun i => leviTensorIntertwiner σ (S i) (A i)) y))
  rw [he, map_smul, e.apply_symm_apply, e.apply_symm_apply]

end Generic

section Padic

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

/-- The normalizing character in flattened coordinates is the product of the
normalizing characters of the inner Levi factors. -/
theorem relativeLeviHalfModulus_eq_prod (m : (B.flatten S).Levi D.Carrier) :
    relativeLeviHalfModulus T B S m =
      ∏ i, T.leviHalfModulus (S i) (flattenedLeviProductEquiv D.Carrier B S m i) := by
  change T.refinedLeviHalfModulus B S (flattenedLeviEquiv D.Carrier B S m) = _
  rw [T.refinedLeviHalfModulus_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  change T.leviHalfModulus (S i)
      ((refinedLeviEquiv D.Carrier B S).symm (flattenedLeviEquiv D.Carrier B S m) i) = _
  rw [flattenedLeviEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- The same product formula with the inner half moduli of the general
local-field data of the supplied realization. -/
theorem relativeLeviHalfModulus_eq_prod_ofInstances (m : (B.flatten S).Levi D.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    relativeLeviHalfModulus T B S m =
      ∏ i, LocalFieldData.leviHalfModulus (LocalFieldData.ofInstances D.Carrier) (S i)
        (flattenedLeviProductEquiv D.Carrier B S m i) :=
  relativeLeviHalfModulus_eq_prod T B S m

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]
  {V : Type z} [AddCommGroup V] [Module ℂ V]

/-- The normalization of relative induction commutes with tensor induction.
A scalar relating the coefficient twisting operators is retained by the
induced operators. -/
theorem relativeNormalizedInduction_tensor_twisted
    (ρ : Representation ℂ ((B.flatten S).Levi D.Carrier) V)
    (σ : D.Carrier ≃ₐ[F] D.Carrier)
    (b : (twist (relativeLeviHalfModulus T B S) ρ).Equiv
      ((twist (relativeLeviHalfModulus T B S) ρ).comp (leviAut σ (B.flatten S)).toMonoidHom))
    (a : ℂ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F D.Carrier]
      {W : (i : Fin B.length) → Fin (S i).length → Type z}
      [∀ i j, AddCommGroup (W i j)] [∀ i j, Module ℂ (W i j)]
      (π : ∀ i j, Representation ℂ (GeneralLinear ((S i).size j) D.Carrier) (W i j))
      (A : ∀ i j, SigmaIntertwiner σ ((S i).size j) (π i j))
      (e : ρ.Equiv (flattenedLeviTensor B S (fun i => (S i).blockTensor (π i)))),
    (∀ x, e (b x) = a • flattenedLeviTensorIntertwiner σ B S
        (fun i => (S i).blockTensor (π i)) (fun i => leviTensorIntertwiner σ (S i) (A i)) (e x)) →
    ∃ J : (FiniteTensor.external (fun i =>
        (LocalFieldData.ofInstances D.Carrier).normalizedProductInduced (S i) (π i))).Equiv
        (smoothInduced (relParabolic D.Carrier B (B.flatten S))
          ((twist (relativeLeviHalfModulus T B S) ρ).comp
            (relProjection D.Carrier B (B.flatten S)))),
      ∀ w, relInducedSigmaIntertwiner σ B (B.flatten S)
          (twist (relativeLeviHalfModulus T B S) ρ) b (J w) =
        a • J (leviTensorIntertwiner σ B (fun i => inducedSigmaIntertwiner σ (S i) (A i)) w) := by
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  intro _ W _ _ π A e he
  exact relativeNormalizedInduction_tensor_twisted_of_prod B S π (relativeLeviHalfModulus T B S)
    (relativeLeviHalfModulus_eq_prod_ofInstances T B S) ρ σ b a A e he

end Padic

end Langlands.BaseChange.TwistedLeviPaleyWiener
