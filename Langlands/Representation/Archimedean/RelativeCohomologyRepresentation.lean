import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients
import Langlands.Representation.SemisimpleIntertwining
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors

/-!
# A commuting group action on relative cohomology

Let `(ρ, π)` be an action of a pair `(𝔤, K)` on `V` and let `σ` be a representation of a monoid
`G` on `V` commuting with `ρ` and `π`. Each `σ g` is a coefficient intertwiner, and so is
`σ g ⊗ 1` on `V ⊗ E` for a second action `(ξK, ξL)` on `E`. Applying `cohomologyMap` gives the
representation `tensorCohomologyRepresentation` of `G` on `H^q(𝔤, K; V ⊗ E)`.
See `RelativeCohomologyRepresentation.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V E G : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] [Monoid G]
  (P : HarishChandraPair K L)
  (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (σ : Representation ℂ G V)
  (hK : ∀ g k, σ g * ρ k = ρ k * σ g) (hL : ∀ g x, σ g * π x = π x * σ g)
  (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- The operator `σ g`, which commutes with `ρ` and `π`, as a coefficient intertwiner. -/
def commutingCoefficientIntertwiner (g : G) : coefficientIntertwiners ρ π ρ π :=
  ⟨σ g, mem_coefficientIntertwiners.mpr
    ⟨fun k v => LinearMap.congr_fun (hK g k) v, fun x v => LinearMap.congr_fun (hL g x) v⟩⟩

@[simp] theorem commutingCoefficientIntertwiner_coe (g : G) :
    (commutingCoefficientIntertwiner ρ π σ hK hL g).1 = σ g :=
  rfl

/-- The representation of `G` on `H^q(𝔤, K; V ⊗ E)` in which `g` acts through the coefficient
map `σ g ⊗ 1`. -/
def tensorCohomologyRepresentation (q : ℕ) :
    Representation ℂ G (P.tensorCohomology ρ π ξK ξL q) where
  toFun g := P.cohomologyMap
    (tensorRightCoefficientIntertwiners ξK ξL (commutingCoefficientIntertwiner ρ π σ hK hL g)) q
  map_one' := by
    have h : tensorRightCoefficientIntertwiners ξK ξL
        (commutingCoefficientIntertwiner ρ π σ hK hL 1) =
        coefficientIntertwinersId (ρ.tprod ξK) (lieTensorRepresentation π ξL) := by
      apply Subtype.ext
      apply TensorProduct.ext'
      intro v e
      simp only [tensorRightCoefficientIntertwiners_apply_tmul,
        commutingCoefficientIntertwiner_coe, map_one]
      rfl
    simp only [h, cohomologyMap_id]
    rfl
  map_mul' g h := by
    have he : tensorRightCoefficientIntertwiners ξK ξL
        (commutingCoefficientIntertwiner ρ π σ hK hL (g * h)) =
        coefficientIntertwinersComp
          (tensorRightCoefficientIntertwiners ξK ξL (commutingCoefficientIntertwiner ρ π σ hK hL h))
          (tensorRightCoefficientIntertwiners ξK ξL
            (commutingCoefficientIntertwiner ρ π σ hK hL g)) := by
      apply Subtype.ext
      apply TensorProduct.ext'
      intro v e
      simp only [tensorRightCoefficientIntertwiners_apply_tmul,
        commutingCoefficientIntertwiner_coe, map_mul]
      rfl
    simp only [he, cohomologyMap_comp]
    rfl

/-- On the class of a cocycle `z`, the element `g` acts by the class of `(σ g ⊗ 1) ∘ z`. -/
theorem tensorCohomologyRepresentation_mk (q : ℕ) (g : G)
    (z : P.cocycles (ρ.tprod ξK) (lieTensorRepresentation π ξL) q)
    (hz : ((σ g).rTensor E).compAlternatingMap
        (z : L [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] E) ∈ P.cocycles (ρ.tprod ξK) (lieTensorRepresentation π ξL) q) :
    P.tensorCohomologyRepresentation ρ π σ hK hL ξK ξL q g (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨_, hz⟩ :=
  rfl

variable (L E) in
/-- The representation of `G` on `V ⊗ E`-valued alternating maps by postcomposition with
`σ g ⊗ 1`. -/
def alternatingRTensorRepresentation (q : ℕ) :
    Representation ℂ G (L [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] E) where
  toFun g := ((σ g).rTensor E).compAlternatingMapₗ ℂ
  map_one' := by
    apply LinearMap.ext
    intro z
    apply AlternatingMap.ext
    intro x
    change ((σ 1).rTensor E) (z x) = z x
    rw [map_one]
    exact LinearMap.rTensor_id_apply _ _ _
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    apply AlternatingMap.ext
    intro x
    change ((σ (g * h)).rTensor E) (z x) = ((σ g).rTensor E) (((σ h).rTensor E) (z x))
    rw [map_mul, LinearMap.rTensor_mul]
    rfl

/-- The cocycles of `V ⊗ E` form a subrepresentation of the alternating maps. -/
def tensorCocycleSubrepresentation (q : ℕ) :
    Subrepresentation (alternatingRTensorRepresentation L E σ q) where
  toSubmodule := P.cocycles (ρ.tprod ξK) (lieTensorRepresentation π ξL) q
  apply_mem_toSubmodule g _ hz :=
    P.compAlternatingMap_mem_cocycles
      (tensorRightCoefficientIntertwiners ξK ξL (commutingCoefficientIntertwiner ρ π σ hK hL g)) hz

omit [Monoid G] in
/-- For a basis `b` of `E`, an element of `V ⊗ E` vanishes when all its coordinates
`(1 ⊗ b^*_e)(t) ∈ V` vanish. -/
theorem eq_zero_of_coord_rTensor {ι : Type*} (b : Module.Basis ι ℂ E) (t : V ⊗[ℂ] E)
    (h : ∀ e, TensorProduct.rid ℂ V ((b.coord e).lTensor V t) = 0) : t = 0 := by
  classical
  have hc : ∀ (s : V ⊗[ℂ] E) e, TensorProduct.equivFinsuppOfBasisRight b s e =
      TensorProduct.rid ℂ V ((b.coord e).lTensor V s) := by
    intro s e
    induction s using TensorProduct.inductionOn with
    | tmul v e' =>
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, Module.Basis.coord_apply]
    | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, map_add, map_add]
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext e
  rw [hc, h, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- **Semisimplicity of relative cohomology.** If `𝔤` and `E` are finite-dimensional and `σ` is
semisimple, then `G` acts semisimply on `H^q(𝔤, K; V ⊗ E)`. The cocycles embed equivariantly
into finitely many copies of `V`, by evaluating at tuples of basis vectors of `𝔤` and taking
coordinates in a basis of `E`, and the cohomology is an equivariant quotient of the cocycles. -/
theorem isSemisimpleRepresentation_tensorCohomologyRepresentation [Module.Finite ℂ L]
    [Module.Finite ℂ E] (hσ : σ.IsSemisimpleRepresentation) (q : ℕ) :
    (P.tensorCohomologyRepresentation ρ π σ hK hL ξK ξL q).IsSemisimpleRepresentation := by
  let bL := Module.Free.chooseBasis ℂ L
  let bE := Module.Free.chooseBasis ℂ E
  let S := P.tensorCocycleSubrepresentation ρ π σ hK hL ξK ξL q
  let c : ((Fin q → Module.Free.ChooseBasisIndex ℂ L) × Module.Free.ChooseBasisIndex ℂ E) →
      (L [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] E) →ₗ[ℂ] V := fun i =>
    { toFun := fun z => TensorProduct.rid ℂ V ((bE.coord i.2).lTensor V (z fun j => bL (i.1 j)))
      map_add' := fun z w => by simp
      map_smul' := fun a z => by simp }
  have hcoord : ∀ (e : Module.Free.ChooseBasisIndex ℂ E) (g : G) (t : V ⊗[ℂ] E),
      TensorProduct.rid ℂ V ((bE.coord e).lTensor V ((σ g).rTensor E t)) =
        σ g (TensorProduct.rid ℂ V ((bE.coord e).lTensor V t)) := by
    intro e g t
    induction t using TensorProduct.inductionOn with
    | tmul v e' => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
  have hA : (alternatingRTensorRepresentation L E σ q).IsSemisimpleRepresentation := by
    refine Langlands.Representation.isSemisimpleRepresentation_of_jointly_injective hσ c ?_ ?_
    · intro i g z
      exact hcoord i.2 g (z fun j => bL (i.1 j))
    · intro z hz
      apply bL.ext_alternating
      intro v _
      rw [zero_apply]
      exact eq_zero_of_coord_rTensor bE _ fun e => hz (v, e)
  exact Langlands.Representation.isSemisimpleRepresentation_of_subquotient hA
    (P.cocycles (ρ.tprod ξK) (lieTensorRepresentation π ξL) q)
    (fun g _ hz => S.apply_mem_toSubmodule g hz)
    (P.coboundaries (ρ.tprod ξK) (lieTensorRepresentation π ξL) q)
    (P.tensorCohomologyRepresentation ρ π σ hK hL ξK ξL q)
    (fun g z => P.tensorCohomologyRepresentation_mk ρ π σ hK hL ξK ξL q g z
      (S.apply_mem_toSubmodule g z.2))

end Langlands.Archimedean.HarishChandraPair
