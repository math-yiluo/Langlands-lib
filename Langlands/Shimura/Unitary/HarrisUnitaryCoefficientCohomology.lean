import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientFactor

/-!
# Cohomology of the Harris unitary group with a coefficient system split at the distinguished place

See `HarrisUnitaryCoefficientCohomology.md`.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {K L V W W' S : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup S] [Module ℂ S]

/-- A bijective coefficient intertwiner induces an isomorphism of relative cohomology. -/
def cohomologyEquivOfBijective (P : HarishChandraPair K L) {ρ : Representation ℂ K V}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {ρ' : Representation ℂ K W} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    (f : coefficientIntertwiners ρ' π' ρ π) (hf : Function.Bijective f.1) (q : ℕ) :
    P.cohomology ρ' π' q ≃ₗ[ℂ] P.cohomology ρ π q :=
  P.cohomologyEquivOfValues f hf.1 (fun _ _ _ x => by
    rw [LinearMap.range_eq_top.mpr hf.2]
    exact Submodule.mem_top) q

@[simp] theorem cohomologyEquivOfBijective_apply (P : HarishChandraPair K L)
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {ρ' : Representation ℂ K W}
    {π' : L →ₗ⁅ℂ⁆ Module.End ℂ W} (f : coefficientIntertwiners ρ' π' ρ π)
    (hf : Function.Bijective f.1) (q : ℕ) (c : P.cohomology ρ' π' q) :
    P.cohomologyEquivOfBijective f hf q c = P.cohomologyMap f q c := rfl

variable {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {σK : Representation ℂ K W} {σ : L →ₗ⁅ℂ⁆ Module.End ℂ W}
  {σK' : Representation ℂ K W'} {σ' : L →ₗ⁅ℂ⁆ Module.End ℂ W'}

/-- Tensoring a coefficient intertwiner on the left with the identity of `V`. -/
def coefficientIntertwinersLTensor (f : coefficientIntertwiners σK σ σK' σ') :
    coefficientIntertwiners (ρ.tprod σK) (lieTensorRepresentation π σ) (ρ.tprod σK')
      (lieTensorRepresentation π σ') :=
  ⟨f.1.lTensor V, mem_coefficientIntertwiners.mpr
    ⟨fun k t => by
      induction t using TensorProduct.inductionOn with
      | tmul v w =>
        simp only [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
          (mem_coefficientIntertwiners.mp f.2).1]
      | add a b ha hb => simp only [map_add, ha, hb],
     fun x t => by
      induction t using TensorProduct.inductionOn with
      | tmul v w =>
        simp only [lieTensorRepresentation_tmul, map_add, LinearMap.lTensor_tmul,
          (mem_coefficientIntertwiners.mp f.2).2]
      | add a b ha hb => simp only [map_add, ha, hb]⟩⟩

@[simp] theorem coefficientIntertwinersLTensor_coe (f : coefficientIntertwiners σK σ σK' σ') :
    (coefficientIntertwinersLTensor (ρ := ρ) (π := π) f).1 = f.1.lTensor V := rfl

variable (ρ π σK σ) in
/-- The associativity `(V ⊗ W) ⊗ S ≅ V ⊗ (W ⊗ S)` as a coefficient intertwiner. -/
def coefficientIntertwinersAssoc (τK : Representation ℂ K S) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ S) :
    coefficientIntertwiners ((ρ.tprod σK).tprod τK)
      (lieTensorRepresentation (lieTensorRepresentation π σ) τ)
      (ρ.tprod (σK.tprod τK)) (lieTensorRepresentation π (lieTensorRepresentation σ τ)) :=
  ⟨(TensorProduct.assoc ℂ V W S).toLinearMap, mem_coefficientIntertwiners.mpr
    ⟨fun k t => by
      induction t using TensorProduct.inductionOn with
      | tmul vw s =>
        induction vw using TensorProduct.inductionOn with
        | tmul v w =>
          simp only [Representation.tprod_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
            TensorProduct.assoc_tmul]
        | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb],
     fun x t => by
      induction t using TensorProduct.inductionOn with
      | tmul vw s =>
        induction vw using TensorProduct.inductionOn with
        | tmul v w =>
          simp only [lieTensorRepresentation_tmul, TensorProduct.add_tmul, map_add,
            LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.tmul_add, add_assoc]
        | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb]⟩⟩

@[simp] theorem coefficientIntertwinersAssoc_coe (τK : Representation ℂ K S)
    (τ : L →ₗ⁅ℂ⁆ Module.End ℂ S) :
    (coefficientIntertwinersAssoc ρ π σK σ τK τ).1 = (TensorProduct.assoc ℂ V W S).toLinearMap :=
  rfl

/-- The tensor product of two modules satisfying the compatibility
`ρ(k) π(X) = π(Ad(k) X) ρ(k)` satisfies it. -/
theorem tensor_hcov (P : HarishChandraPair K L)
    (hρ : ∀ (k : K) (x : L) (v : V), ρ k (π x v) = π (P.ad k x) (ρ k v))
    (hσ : ∀ (k : K) (x : L) (w : W), σK k (σ x w) = σ (P.ad k x) (σK k w))
    (k : K) (x : L) (t : V ⊗[ℂ] W) :
    ρ.tprod σK k (lieTensorRepresentation π σ x t) =
      lieTensorRepresentation π σ (P.ad k x) (ρ.tprod σK k t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [Representation.tprod_apply, lieTensorRepresentation_tmul, map_add,
      TensorProduct.map_tmul, hρ, hσ]
  | add a b ha hb => simp only [map_add, ha, hb]

end General

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Splitting

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (harrisUnitaryK n I d) V}
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

variable (ρ) in
/-- `K₀,∞` acting on `V ⊗ M` by `ρ(k) ⊗ ρ_M(k)`. -/
abbrev harrisCoefficientPartK : Representation ℂ (harrisUnitaryK n I d) (V ⊗[ℂ] M.toSubmodule) :=
  ρ.tprod ((harrisFactorPartK M).comp (harrisUnitaryK n I d).subtype)

variable (π) in
/-- `∏ 𝔤𝔩_n(ℂ)` acting on `V ⊗ M` by `π(X) ⊗ 1 + 1 ⊗ π_M(X)`. -/
abbrev harrisCoefficientPartLie (hξ : IsHarrisUnitaryDifferential ξK ξ) :
    HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] M.toSubmodule) :=
  lieTensorRepresentation π (harrisFactorPartLie M hξ)

/-- The actions on `V ⊗ M` are compatible when those on `V` are. -/
theorem harrisCoefficientPart_hcov (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hρ : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : V),
      ρ k (π X v) = π ((harrisUnitaryPair n I d).ad k X) (ρ k v))
    (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (t : V ⊗[ℂ] M.toSubmodule) :
    harrisCoefficientPartK ρ M k (harrisCoefficientPartLie π M hξ X t) =
      harrisCoefficientPartLie π M hξ ((harrisUnitaryPair n I d).ad k X)
        (harrisCoefficientPartK ρ M k t) :=
  tensor_hcov (harrisUnitaryPair n I d) hρ (harrisFactorPart_hcov M hξ) k X t

/-- The map `(V ⊗ M) ⊗ Hom_{K'}(M, W) → V ⊗ W`, `(v ⊗ m) ⊗ T ↦ v ⊗ T m`, as a coefficient
intertwiner of `harrisUnitaryPair n I d`. -/
def harrisCoefficientSplitting (hξ : IsHarrisUnitaryDifferential ξK ξ) :
    coefficientIntertwiners
      (harrisFactorTensorK n d (harrisCoefficientPartK ρ M)
        ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype))
      (harrisFactorTensorLie n d (harrisCoefficientPartLie π M hξ)
        (harrisFactorMultiplicityLie M hξ))
      (ρ.tprod (ξK.comp (harrisUnitaryK n I d).subtype)) (lieTensorRepresentation π ξ) :=
  coefficientIntertwinersComp
    (coefficientIntertwinersAssoc ρ π _ _ _ _)
    (coefficientIntertwinersLTensor (harrisFactorEvaluationIntertwiner M hξ))

theorem harrisCoefficientSplitting_tmul (hξ : IsHarrisUnitaryDifferential ξK ξ) (v : V)
    (m : M.toSubmodule) (T : harrisFactorMultiplicity M) :
    (harrisCoefficientSplitting (ρ := ρ) (π := π) M hξ).1 ((v ⊗ₜ m) ⊗ₜ T) = v ⊗ₜ T m := by
  change (harrisFactorEvaluation M).lTensor V (TensorProduct.assoc ℂ V _ _ ((v ⊗ₜ m) ⊗ₜ T)) = _
  rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, harrisFactorEvaluation_tmul]

/-- The splitting map is bijective when `W` is finite-dimensional, `ξ` is an irreducible
differential of `ξK` and `M` is irreducible. -/
theorem harrisCoefficientSplitting_bijective [FiniteDimensional ℂ W]
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirr : IsIrreducibleLieRepresentation ξ)
    (hM : IsAtom M) :
    Function.Bijective (harrisCoefficientSplitting (ρ := ρ) (π := π) M hξ).1 := by
  have he : Function.Bijective ((harrisFactorEvaluation M).lTensor V) :=
    ((harrisFactorEvaluationEquiv M hξ hirr hM).lTensor V).bijective
  exact he.comp (TensorProduct.assoc ℂ V _ _).bijective

end Splitting

section Cohomology

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (harrisUnitaryK n I d) V}
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  (hρ : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (v : V),
    ρ k (π X v) = π ((harrisUnitaryPair n I d).ad k X) (ρ k v))
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirr : IsIrreducibleLieRepresentation ξ)
  (M : Subrepresentation (harrisFactorComplementRep ξK)) (hM : IsAtom M)

/-- **Cohomology with a split coefficient system.** For a module `V` of `harrisUnitaryPair n I d`
and a coefficient system `W` split at `d` as `M ⊗ S` (`harrisFactorEvaluationEquiv`), the
relative cohomology of the product pair with coefficients in `V ⊗ W` is isomorphic to the
relative cohomology of the one-factor pair with coefficients in `(V ⊗ M)₀ ⊗ S`, where
`(V ⊗ M)₀` is the subspace on which the factors away from `d` act trivially. -/
def harrisCoefficientCohomologyEquiv (q : ℕ) :
    (harrisUnitaryPair n Unit ()).tensorCohomology
        (harrisFactorVectorsUnitK n d (harrisCoefficientPart_hcov M hξ hρ))
        (harrisFactorVectorsUnitLie n d (harrisCoefficientPart_hcov M hξ hρ))
        ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype)
        (harrisFactorMultiplicityLie M hξ) q ≃ₗ[ℂ]
      harrisUnitaryTensorCohomology ρ π ξK ξ q :=
  (harrisFactorTensorCohomologyEquiv n d (harrisCoefficientPart_hcov M hξ hρ)
      (harrisFactorMultiplicity_hcov M hξ) q).trans
    ((harrisUnitaryPair n I d).cohomologyEquivOfBijective (harrisCoefficientSplitting M hξ)
      (harrisCoefficientSplitting_bijective M hξ hirr hM) q)

include hρ hirr hM in
/-- The cohomology of `V ⊗ W` is nonzero in degree `q` exactly when that of the one-factor pair
with coefficients in `(V ⊗ M)₀ ⊗ S` is. -/
theorem nontrivial_harrisUnitaryTensorCohomology_iff (q : ℕ) :
    Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ q) ↔
      Nontrivial ((harrisUnitaryPair n Unit ()).tensorCohomology
        (harrisFactorVectorsUnitK n d (harrisCoefficientPart_hcov M hξ hρ))
        (harrisFactorVectorsUnitLie n d (harrisCoefficientPart_hcov M hξ hρ))
        ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype)
        (harrisFactorMultiplicityLie M hξ) q) :=
  ⟨fun _ => (harrisCoefficientCohomologyEquiv hρ hξ hirr M hM q).symm.injective.nontrivial,
    fun _ => (harrisCoefficientCohomologyEquiv hρ hξ hirr M hM q).injective.nontrivial⟩

end Cohomology

end Langlands.Shimura
