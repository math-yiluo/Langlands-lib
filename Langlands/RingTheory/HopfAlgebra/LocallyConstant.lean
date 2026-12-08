import Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist

/-! # The Hopf algebra of locally constant functions on a profinite group

Let `R` be a commutative ring and `Γ` a compact totally disconnected topological group. The
`R`-algebra `LocallyConstant Γ R` of locally constant functions `Γ → R`, with the pointwise
product, is a commutative Hopf algebra (`instHopfAlgebra`, a global instance) with

* comultiplication `f ↦ ((γ₁, γ₂) ↦ f(γ₁ γ₂))`, stated through the injective linear map
  `tensorProd : f ⊗ g ↦ ((γ₁, γ₂) ↦ f(γ₁) g(γ₂))` to `LocallyConstant (Γ × Γ) R`
  (`tensorProd_comul`, `tensorProd_injective`);
* counit `f ↦ f(1)` (`counit_apply`);
* antipode `f ↦ f ∘ inv` (`antipode_apply`).

The structure is the special case of `Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist` in
which the Hopf algebra is `R` itself, graded by the trivial group through the unit
`R → R[Unit]`, with the trivial twisting data `DoubleTwistDatum.trivial` over the trivial group:
`TrivialTwist R Γ`. Its product is the twisted product for the cocycle `1`, which is the
pointwise product, so the identity is an algebra isomorphism `toPointwise` onto
`LocallyConstant Γ R`, and the Hopf structure is transported along it
(`Langlands.RingTheory.HopfAlgebra.Exhaustion` with a one-element family).
-/

noncomputable section

universe u v x y

open TensorProduct

namespace Langlands.RingTheory

namespace GroupAlgebraComodule

/-- The trivial twisting data: `σ_m(e₁, e₂) = 1` and `τ_e(a, b) = 1`. -/
def DoubleTwistDatum.trivial (R : Type u) [CommRing R] (M : Type v) [AddCommMonoid M]
    (E : Type x) [Group E] : DoubleTwistDatum R M E where
  σ _ _ _ := 1
  τ _ _ _ := 1
  σ_one_left _ _ := rfl
  σ_one_right _ _ := rfl
  σ_cocycle _ _ _ _ := rfl
  isSymmetricCocycle_τ _ := isSymmetricCocycle_one
  τ_one _ _ := rfl
  compat _ _ _ _ := by simp only [mul_one]

/-- The unit `R → R[M]` is a central bialgebra homomorphism. -/
theorem isCentral_unitBialgHom (R : Type u) [CommRing R] (M : Type v) [AddCommMonoid M] :
    IsCentral (Bialgebra.unitBialgHom R (AddMonoidAlgebra R M)) := by
  refine LinearMap.ext_ring ?_
  change TensorProduct.comm R R (AddMonoidAlgebra R M)
      ((Bialgebra.unitBialgHom R (AddMonoidAlgebra R M) : R →ₗ[R] AddMonoidAlgebra R M).lTensor R
        ((1 : R) ⊗ₜ[R] (1 : R))) =
    (Bialgebra.unitBialgHom R (AddMonoidAlgebra R M) : R →ₗ[R] AddMonoidAlgebra R M).rTensor R
      ((1 : R) ⊗ₜ[R] (1 : R))
  rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul]

end GroupAlgebraComodule

namespace LocallyConstantHopf

open GroupAlgebraComodule

variable (R : Type u) [CommRing R] (Γ : Type x) [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ]

omit [IsTopologicalGroup Γ] in
/-- The trivial homomorphism `Γ → Unit` has open kernel. -/
theorem isOpen_ker_one : IsOpen ((1 : Γ →* Unit).ker : Set Γ) := by
  rw [MonoidHom.ker_one, Subgroup.coe_top]
  exact isOpen_univ

/-- The double twist over `Γ` of the Hopf algebra `R` (graded through the unit `R → R[Unit]`)
with the trivial twisting data. -/
abbrev TrivialTwist : Type (max x u) :=
  ProfiniteDoubleTwist (Bialgebra.unitBialgHom R (AddMonoidAlgebra R Unit))
    (DoubleTwistDatum.trivial R Unit Unit) (1 : Γ →* Unit) (isOpen_ker_one Γ)

/-- The identity, an algebra homomorphism from the trivial double twist to the locally constant
functions with the pointwise product. -/
def toPointwise : TrivialTwist R Γ →ₐ[R] LocallyConstant Γ R where
  toFun F := ProfiniteDoubleTwist.toLocallyConstant _ _ _ _ F
  map_one' := rfl
  map_mul' F G := LocallyConstant.ext fun g =>
    twistMul_one_cocycle (isComodule_coaction _) (F g) (G g)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

@[simp]
theorem toPointwise_apply (F : TrivialTwist R Γ) (g : Γ) : toPointwise R Γ F g = F g :=
  rfl

/-- The counit `f ↦ f(1)`. -/
def counit : LocallyConstant Γ R →ₗ[R] R :=
  LocallyConstant.evalₗ R 1

/-- The antipode `f ↦ f ∘ inv`. -/
def antipode : LocallyConstant Γ R →ₗ[R] LocallyConstant Γ R :=
  LocallyConstant.comapₗ R ⟨fun g => g⁻¹, continuous_inv⟩

variable [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

/-- The Hopf algebra structure of the trivial double twist. -/
private local instance trivialTwistHopfAlgebra : HopfAlgebra R (TrivialTwist R Γ) :=
  ProfiniteDoubleTwist.hopfAlgebra _ _ _ _ (isCentral_unitBialgHom R Unit)

/-- The comultiplication, transported from the trivial double twist. -/
def comul : LocallyConstant Γ R →ₗ[R] LocallyConstant Γ R ⊗[R] LocallyConstant Γ R :=
  TensorProduct.map (toPointwise R Γ).toLinearMap (toPointwise R Γ).toLinearMap ∘ₗ
    ProfiniteDoubleTwist.comul _ _ _ _ ∘ₗ
      (ProfiniteDoubleTwist.toLocallyConstant _ _ _ (isOpen_ker_one Γ)).symm.toLinearMap

theorem isHopfExhaustion :
    HopfAlgebra.IsHopfExhaustion (fun _ : Unit => TrivialTwist R Γ) (fun _ => toPointwise R Γ)
      (comul R Γ) (counit R Γ) (antipode R Γ) where
  comul_comp _ := LinearMap.ext fun _ => rfl
  counit_comp _ := LinearMap.ext fun _ => rfl
  antipode_comp _ := LinearMap.ext fun F => LocallyConstant.ext fun g => by
    change F g⁻¹ = HopfAlgebra.antipode R (weightScale
      (coaction (Bialgebra.unitBialgHom R (AddMonoidAlgebra R Unit))).toLinearMap
      (fun m => ((DoubleTwistDatum.trivial R Unit Unit).antipodeScalar m ((1 : Γ →* Unit) g) : R))
      (F g⁻¹))
    have h : (fun m => ((DoubleTwistDatum.trivial R Unit Unit).antipodeScalar m
        ((1 : Γ →* Unit) g) : R)) = fun _ => (1 : R) := by
      funext m
      simp [DoubleTwistDatum.antipodeScalar, DoubleTwistDatum.trivial]
    rw [h, weightScale_one, CommSemiring.antipode_eq_id, LinearMap.id_apply]
  exists_mem_range b₁ b₂ := ⟨(), b₁, b₂, rfl, rfl⟩

/-- The Hopf algebra of locally constant functions `Γ → R`. -/
instance instHopfAlgebra : HopfAlgebra R (LocallyConstant Γ R) :=
  HopfAlgebra.hopfAlgebraOfExhaustion (isHopfExhaustion R Γ)

theorem comul_eq : Coalgebra.comul (R := R) (A := LocallyConstant Γ R) = comul R Γ :=
  rfl

/-- The counit is evaluation at the identity. -/
theorem counit_apply (f : LocallyConstant Γ R) : Coalgebra.counit (R := R) f = f 1 :=
  rfl

/-- The antipode is composition with the inversion. -/
theorem antipode_apply (f : LocallyConstant Γ R) :
    HopfAlgebra.antipode R f = f.comap ⟨fun g => g⁻¹, continuous_inv⟩ :=
  rfl

theorem antipode_apply_apply (f : LocallyConstant Γ R) (g : Γ) :
    HopfAlgebra.antipode R f g = f g⁻¹ :=
  rfl

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
variable {Γ} in
/-- The product of locally constant functions on the two factors. -/
def tensorProd : LocallyConstant Γ R ⊗[R] LocallyConstant Γ R →ₗ[R] LocallyConstant (Γ × Γ) R :=
  TensorProduct.lift ((LinearMap.mul R (LocallyConstant (Γ × Γ) R)).compl₁₂
    (LocallyConstant.comapₗ R ContinuousMap.fst) (LocallyConstant.comapₗ R ContinuousMap.snd))

omit [Group Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
@[simp]
theorem tensorProd_tmul (f g : LocallyConstant Γ R) (p : Γ × Γ) :
    tensorProd R (f ⊗ₜ g) p = f p.1 * g p.2 :=
  rfl

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem tensorProd_map_toPointwise (s : TrivialTwist R Γ ⊗[R] TrivialTwist R Γ) (g₁ g₂ : Γ) :
    tensorProd R (TensorProduct.map (toPointwise R Γ).toLinearMap (toPointwise R Γ).toLinearMap s)
        (g₁, g₂) =
      TensorProduct.lid R R (ProfiniteDoubleTwist.evalPair _ _ _ _ s g₁ g₂) := by
  induction s using TensorProduct.inductionOn with
  | tmul F G =>
    rw [TensorProduct.map_tmul, ProfiniteDoubleTwist.evalPair_tmul, TensorProduct.lid_tmul,
      smul_eq_mul]
    rfl
  | add s t hs ht =>
    rw [map_add, map_add, LocallyConstant.add_apply, hs, ht, map_add, Pi.add_apply,
      Pi.add_apply, map_add]

omit [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem map_toPointwise_surjective :
    Function.Surjective (TensorProduct.map (toPointwise R Γ).toLinearMap
      (toPointwise R Γ).toLinearMap) := by
  intro t
  refine ⟨TensorProduct.map (ProfiniteDoubleTwist.toLocallyConstant _ _ _
      (isOpen_ker_one Γ)).symm.toLinearMap
    (ProfiniteDoubleTwist.toLocallyConstant _ _ _ (isOpen_ker_one Γ)).symm.toLinearMap t, ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  exact congrArg (fun φ => φ t) (TensorProduct.map_id (R := R)
    (M := LocallyConstant Γ R) (N := LocallyConstant Γ R))

/-- `tensorProd` is injective. -/
theorem tensorProd_injective : Function.Injective (tensorProd (Γ := Γ) R) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨s, rfl⟩ := map_toPointwise_surjective R Γ t
  have hs : ProfiniteDoubleTwist.evalPair _ _ _ _ s = 0 := by
    funext g₁ g₂
    have h := congrArg (fun F => F (g₁, g₂)) ht
    simp only [tensorProd_map_toPointwise, LocallyConstant.zero_apply] at h
    exact (TensorProduct.lid R R).map_eq_zero_iff.1 h
  rw [ProfiniteDoubleTwist.evalPair_injective _ _ _ _ (hs.trans (map_zero _).symm), map_zero]

/-- The comultiplication: `Δ f = ((γ₁, γ₂) ↦ f(γ₁ γ₂))`. -/
theorem tensorProd_comul (f : LocallyConstant Γ R) :
    tensorProd R (Coalgebra.comul (R := R) f) = f.comap ⟨fun p => p.1 * p.2, continuous_mul⟩ := by
  refine LocallyConstant.ext fun ⟨g₁, g₂⟩ => ?_
  change tensorProd R (TensorProduct.map (toPointwise R Γ).toLinearMap
    (toPointwise R Γ).toLinearMap (ProfiniteDoubleTwist.comul _ _ _ _
      ((ProfiniteDoubleTwist.toLocallyConstant _ _ _ (isOpen_ker_one Γ)).symm f))) (g₁, g₂) =
    f (g₁ * g₂)
  rw [tensorProd_map_toPointwise, ProfiniteDoubleTwist.evalPair_comul]
  erw [weightScale_one]
  rw [CommSemiring.comul_apply, TensorProduct.lid_tmul, one_smul]
  rfl

/-- The comultiplication evaluated at a pair. -/
theorem tensorProd_comul_apply (f : LocallyConstant Γ R) (g₁ g₂ : Γ) :
    tensorProd R (Coalgebra.comul (R := R) f) (g₁, g₂) = f (g₁ * g₂) := by
  rw [tensorProd_comul]
  rfl

end LocallyConstantHopf

end Langlands.RingTheory
