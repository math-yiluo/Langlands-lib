import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Subquotients of unramified principal series under extension of the coefficient field -/

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified

section Subquotient

variable {k : Type*} [Field k] {G : Type*} [Group G] {U V W : Type*}
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A subquotient of a subquotient is a subquotient. -/
theorem IsSubquotientOf.trans {ρ : Representation k G U} {π : Representation k G V}
    {τ : Representation k G W} (h₁ : IsSubquotientOf ρ π) (h₂ : IsSubquotientOf π τ) :
    IsSubquotientOf ρ τ := by
  obtain ⟨S₁, f₁, hf₁⟩ := h₁
  obtain ⟨S₂, f₂, hf₂⟩ := h₂
  let N : Submodule k U :=
    { carrier := {x | ∃ h : x ∈ S₁.toSubmodule, f₁ ⟨x, h⟩ ∈ S₂.toSubmodule}
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨S₁.toSubmodule.add_mem hx hy, ?_⟩
        have h : (⟨x + y, S₁.toSubmodule.add_mem hx hy⟩ : S₁.toSubmodule) =
          ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [h, map_add]
        exact S₂.toSubmodule.add_mem hx' hy'
      zero_mem' := by
        refine ⟨S₁.toSubmodule.zero_mem, ?_⟩
        have h : (⟨0, S₁.toSubmodule.zero_mem⟩ : S₁.toSubmodule) = 0 := rfl
        rw [h, map_zero]
        exact S₂.toSubmodule.zero_mem
      smul_mem' := by
        rintro a x ⟨hx, hx'⟩
        refine ⟨S₁.toSubmodule.smul_mem a hx, ?_⟩
        have h : (⟨a • x, S₁.toSubmodule.smul_mem a hx⟩ : S₁.toSubmodule) = a • ⟨x, hx⟩ := rfl
        rw [h, map_smul]
        exact S₂.toSubmodule.smul_mem a hx' }
  have hρ : ∀ (g : G) (x : U) (hx : x ∈ S₁.toSubmodule),
      (⟨ρ g x, S₁.apply_mem_toSubmodule g hx⟩ : S₁.toSubmodule) =
        S₁.toRepresentation g ⟨x, hx⟩ := fun _ _ _ => rfl
  let S : Subrepresentation ρ :=
    { toSubmodule := N
      apply_mem_toSubmodule := by
        rintro g x ⟨hx, hx'⟩
        refine ⟨S₁.apply_mem_toSubmodule g hx, ?_⟩
        rw [hρ g x hx, f₁.isIntertwining]
        exact S₂.apply_mem_toSubmodule g hx' }
  let F₀ : S.toSubmodule →ₗ[k] S₂.toSubmodule :=
    { toFun := fun x => ⟨f₁ ⟨x.1, x.2.1⟩, x.2.2⟩
      map_add' := fun x y => Subtype.ext (map_add f₁ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩)
      map_smul' := fun a x => Subtype.ext (map_smul f₁ a ⟨x.1, x.2.1⟩) }
  have hF₀ : ∀ (g : G) (x : S.toSubmodule),
      F₀ (S.toRepresentation g x) = S₂.toRepresentation g (F₀ x) := by
    intro g x
    apply Subtype.ext
    change f₁ ⟨ρ g x.1, _⟩ = π g (f₁ ⟨x.1, x.2.1⟩)
    rw [hρ, f₁.isIntertwining]
  let F : S.toRepresentation.IntertwiningMap τ :=
    (f₂.toLinearMap ∘ₗ F₀).intertwiningMap_of_isIntertwiningMap _ _ (fun g x => by
      change f₂ (F₀ (S.toRepresentation g x)) = τ g (f₂ (F₀ x))
      rw [hF₀, f₂.isIntertwining])
  refine ⟨S, F, fun w => ?_⟩
  obtain ⟨z, rfl⟩ := hf₂ w
  obtain ⟨y, hy⟩ := hf₁ z.1
  have hmem : y.1 ∈ S.toSubmodule := ⟨y.2, by
    change f₁.toLinearMap y ∈ S₂.toSubmodule
    rw [hy]
    exact z.2⟩
  refine ⟨⟨y.1, hmem⟩, ?_⟩
  change f₂ (F₀ ⟨y.1, hmem⟩) = f₂ z
  congr 1
  exact Subtype.ext hy

/-- Subquotients are preserved by restriction along a group homomorphism. -/
theorem IsSubquotientOf.comp {H : Type*} [Group H] (φ : H →* G)
    {π : Representation k G V} {τ : Representation k G W} (h : IsSubquotientOf π τ) :
    IsSubquotientOf (π.comp φ) (τ.comp φ) := by
  obtain ⟨S, f, hf⟩ := h
  exact ⟨⟨S.toSubmodule, fun g _ hv => S.apply_mem_toSubmodule (φ g) hv⟩,
    ⟨f.toLinearMap, fun g => f.isIntertwining' (φ g)⟩, hf⟩

/-- A subquotient is transported along an equivalence of the quotient representation. -/
theorem IsSubquotientOf.of_equiv {π : Representation k G V} {τ : Representation k G W}
    {τ' : Representation k G U} (h : IsSubquotientOf π τ) (e : τ.Equiv τ') :
    IsSubquotientOf π τ' := by
  obtain ⟨S, f, hf⟩ := h
  exact ⟨S, e.toIntertwiningMap.comp f, e.bijective.2.comp hf⟩

/-- Every representation is a subquotient of itself. -/
theorem IsSubquotientOf.refl (π : Representation k G V) : IsSubquotientOf π π :=
  ⟨⊤, ⟨Submodule.subtype _, fun _ => rfl⟩, fun v => ⟨⟨v, trivial⟩, rfl⟩⟩

end Subquotient

section Functions

variable {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra Ω Ω']

/-- For a field extension `Ω'/Ω` and a set `X`, the extension of scalars
`Ω' ⊗_Ω (X → Ω) → (X → Ω')`, `a ⊗ f ↦ a · f`, is injective. -/
theorem liftBaseChange_compLeft_injective (X : Type*) :
    Function.Injective (LinearMap.liftBaseChange Ω' ((Algebra.linearMap Ω Ω').compLeft X)) := by
  classical
  let b := Module.Basis.ofVectorSpace Ω Ω'
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨m, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  have hm : m = 0 := by
    ext i t
    have h1 := congrFun hz t
    simp only [Finsupp.sum, map_sum, LinearMap.liftBaseChange_tmul, Finset.sum_apply,
      Pi.smul_apply, LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
      smul_eq_mul, Pi.zero_apply] at h1
    have h2 : ∑ i ∈ m.support, m i t • b i = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
    by_cases hi : i ∈ m.support
    · exact linearIndependent_iff'.mp b.linearIndependent m.support (fun i => m i t) h2 i hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      rfl
  rw [hm]
  simp

end Functions

section Induced

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P : Subgroup G)
variable {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra Ω Ω']
variable (σ : Representation Ω P Ω) (σ' : Representation Ω' P Ω')

/-- Pushing the values of a smooth induced function along the field extension `Ω → Ω'`,
for characters `σ`, `σ'` of `P` compatible with the extension. -/
def inducedScalarMap
    (hσ : ∀ (q : P) (x : Ω), σ' q (algebraMap Ω Ω' x) = algebraMap Ω Ω' (σ q x)) :
    Induction.SmoothFunctions P σ →ₗ[Ω] Induction.SmoothFunctions P σ' where
  toFun f := ⟨⟨fun g => algebraMap Ω Ω' (f.1.1 g), fun q x => by
      change algebraMap Ω Ω' (f.1.1 ((q : G) * x)) = σ' q (algebraMap Ω Ω' (f.1.1 x))
      rw [hσ, ← f.1.2 q x]
      rfl⟩, by
      obtain ⟨K, hK⟩ := f.2
      refine ⟨K, fun k => ?_⟩
      apply Subtype.ext
      funext x
      have h := congrArg (fun F : Representation.coindV P.subtype σ => F.1 x) (hK k)
      exact congrArg (algebraMap Ω Ω') h⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact map_add (algebraMap Ω Ω') (f.1.1 x) (g.1.1 x)
  map_smul' a f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change algebraMap Ω Ω' (a * f.1.1 x) = a • algebraMap Ω Ω' (f.1.1 x)
    rw [map_mul, Algebra.smul_def]

omit [IsTopologicalGroup G] in
variable {P σ σ'} in
theorem inducedScalarMap_apply
    (hσ : ∀ (q : P) (x : Ω), σ' q (algebraMap Ω Ω' x) = algebraMap Ω Ω' (σ q x))
    (f : Induction.SmoothFunctions P σ) (x : G) :
    (inducedScalarMap P σ σ' hσ f).1.1 x = algebraMap Ω Ω' (f.1.1 x) :=
  rfl

variable {P σ σ'} in
theorem inducedScalarMap_equivariant
    (hσ : ∀ (q : P) (x : Ω), σ' q (algebraMap Ω Ω' x) = algebraMap Ω Ω' (σ q x))
    (g : G) (f : Induction.SmoothFunctions P σ) :
    inducedScalarMap P σ σ' hσ (Induction.smoothInduced P σ g f) =
      Induction.smoothInduced P σ' g (inducedScalarMap P σ σ' hσ f) :=
  rfl

/-- The underlying functions of the smooth induced representation. -/
def inducedFunctions (k : Type*) [Field k] (τ : Representation k P k) :
    Induction.SmoothFunctions P τ →ₗ[k] (G → k) :=
  (Representation.coindV P.subtype τ).subtype ∘ₗ
    (smoothVectors (Representation.coind P.subtype τ)).subtype

omit [IsTopologicalGroup G] in
theorem inducedFunctions_injective (k : Type*) [Field k] (τ : Representation k P k) :
    Function.Injective (inducedFunctions P k τ) :=
  Subtype.val_injective.comp Subtype.val_injective

variable {P σ σ'} in
/-- For a subrepresentation `S` of `Ind_P^G(σ)`, the extension of scalars of `S` maps
injectively and `G`-equivariantly into `Ind_P^G(σ')`. -/
theorem inducedScalarExtension_injective
    (hσ : ∀ (q : P) (x : Ω), σ' q (algebraMap Ω Ω' x) = algebraMap Ω Ω' (σ q x))
    (S : Subrepresentation (Induction.smoothInduced P σ)) :
    Function.Injective (LinearMap.liftBaseChange Ω' (inducedScalarMap P σ σ' hσ) ∘ₗ
      S.toSubmodule.subtype.baseChange Ω') := by
  have h : inducedFunctions P Ω' σ' ∘ₗ (LinearMap.liftBaseChange Ω' (inducedScalarMap P σ σ' hσ) ∘ₗ
      S.toSubmodule.subtype.baseChange Ω') =
      LinearMap.liftBaseChange Ω' ((Algebra.linearMap Ω Ω').compLeft G) ∘ₗ
        (inducedFunctions P Ω σ ∘ₗ S.toSubmodule.subtype).baseChange Ω' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a s
    funext x
    change (a • inducedScalarMap P σ σ' hσ s.1).1.1 x = a • algebraMap Ω Ω' (s.1.1.1 x)
    rfl
  have hinj : Function.Injective (LinearMap.liftBaseChange Ω' ((Algebra.linearMap Ω Ω').compLeft G) ∘ₗ
      (inducedFunctions P Ω σ ∘ₗ S.toSubmodule.subtype).baseChange Ω') := by
    refine (liftBaseChange_compLeft_injective G).comp ?_
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _
      ((inducedFunctions_injective P Ω σ).comp Subtype.val_injective)
  have h2 : Function.Injective (inducedFunctions P Ω' σ' ∘
      (LinearMap.liftBaseChange Ω' (inducedScalarMap P σ σ' hσ) ∘ₗ
        S.toSubmodule.subtype.baseChange Ω')) := by
    rw [← LinearMap.coe_comp, h]
    exact hinj
  exact h2.of_comp

variable {P σ σ'} in
theorem inducedScalarExtension_equivariant
    (hσ : ∀ (q : P) (x : Ω), σ' q (algebraMap Ω Ω' x) = algebraMap Ω Ω' (σ q x))
    (S : Subrepresentation (Induction.smoothInduced P σ)) (g : G) (y : Ω' ⊗[Ω] S.toSubmodule) :
    (LinearMap.liftBaseChange Ω' (inducedScalarMap P σ σ' hσ) ∘ₗ
      S.toSubmodule.subtype.baseChange Ω') ((S.toRepresentation g).baseChange Ω' y) =
    Induction.smoothInduced P σ' g ((LinearMap.liftBaseChange Ω' (inducedScalarMap P σ σ' hσ) ∘ₗ
      S.toSubmodule.subtype.baseChange Ω') y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a s =>
    change a • inducedScalarMap P σ σ' hσ (Induction.smoothInduced P σ g s.1) =
      Induction.smoothInduced P σ' g (a • inducedScalarMap P σ σ' hσ s.1)
    rw [inducedScalarMap_equivariant, map_smul]
  | add y z hy hz => simp only [map_add, hy, hz]

variable {L : Type*} [Field L] [Algebra L Ω] [Algebra L Ω'] [IsScalarTower L Ω Ω']
  {V : Type*} [AddCommGroup V] [Module L V]

variable {P σ σ'} in
/-- If the scalar extension `Ω ⊗_L ρ` is a subquotient of `Ind_P^G(σ)` over `Ω`, then the scalar
extension `Ω' ⊗_L ρ` is a subquotient of `Ind_P^G(σ')` over `Ω'`, for characters `σ`, `σ'`
compatible with `Ω → Ω'`. -/
theorem IsSubquotientOf.smoothInduced_scalarExtension
    (hσ : ∀ (q : P) (x : Ω), σ' q (algebraMap Ω Ω' x) = algebraMap Ω Ω' (σ q x))
    {ρ : Representation L G V}
    (h : IsSubquotientOf (Induction.smoothInduced P σ) (scalarExtension Ω ρ)) :
    IsSubquotientOf (Induction.smoothInduced P σ') (scalarExtension Ω' ρ) := by
  obtain ⟨S, f, hf⟩ := h
  set Φ := LinearMap.liftBaseChange Ω' (inducedScalarMap P σ σ' hσ) ∘ₗ
      S.toSubmodule.subtype.baseChange Ω' with hΦ
  have hinj : Function.Injective Φ := inducedScalarExtension_injective hσ S
  let S' : Subrepresentation (Induction.smoothInduced P σ') :=
    { toSubmodule := LinearMap.range Φ
      apply_mem_toSubmodule := by
        rintro g _ ⟨y, rfl⟩
        exact ⟨(S.toRepresentation g).baseChange Ω' y, inducedScalarExtension_equivariant hσ S g y⟩ }
  let e : (Ω' ⊗[Ω] S.toSubmodule) ≃ₗ[Ω'] S'.toSubmodule := LinearEquiv.ofInjective Φ hinj
  let C : (Ω' ⊗[Ω] S.toSubmodule) →ₗ[Ω'] Ω' ⊗[L] V :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange L Ω Ω' Ω' V).toLinearMap ∘ₗ
      f.toLinearMap.baseChange Ω'
  have hC : ∀ (g : G) (y : Ω' ⊗[Ω] S.toSubmodule),
      C ((S.toRepresentation g).baseChange Ω' y) = scalarExtension Ω' ρ g (C y) := by
    intro g y
    induction y using TensorProduct.inductionOn with
    | tmul a s =>
      change TensorProduct.AlgebraTensorModule.cancelBaseChange L Ω Ω' Ω' V
          (a ⊗ₜ f (S.toRepresentation g s)) =
        scalarExtension Ω' ρ g (TensorProduct.AlgebraTensorModule.cancelBaseChange L Ω Ω' Ω' V
          (a ⊗ₜ f s))
      rw [f.isIntertwining]
      induction f s using TensorProduct.inductionOn with
      | tmul b v =>
        rw [scalarExtension_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, scalarExtension_tmul]
      | add u w hu hw => simp only [map_add, TensorProduct.tmul_add, hu, hw]
    | add y z hy hz => simp only [map_add, hy, hz]
  have he : ∀ (g : G) (x : S'.toSubmodule),
      e.symm (S'.toRepresentation g x) = (S.toRepresentation g).baseChange Ω' (e.symm x) := by
    intro g x
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change Induction.smoothInduced P σ' g x.1 =
      Φ ((S.toRepresentation g).baseChange Ω' (e.symm x))
    rw [inducedScalarExtension_equivariant hσ S g]
    congr 1
    exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
  let F : S'.toRepresentation.IntertwiningMap (scalarExtension Ω' ρ) :=
    (C ∘ₗ e.symm.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ (fun g x => by
      change C (e.symm (S'.toRepresentation g x)) = scalarExtension Ω' ρ g (C (e.symm x))
      rw [he, hC])
  refine ⟨S', F, ?_⟩
  change Function.Surjective (C ∘ e.symm)
  refine Function.Surjective.comp ?_ e.symm.surjective
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange L Ω Ω' Ω' V).surjective.comp
    (LinearMap.baseChange_surjective Ω' hf)

end Induced

section PrincipalSeries

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

/-- Extension of scalars along `Ω → Ω'` preserves subquotients of unramified principal series:
if `Ω ⊗_L ρ` is a subquotient of `Ind_B^G(ξ)` over `Ω`, then `Ω' ⊗_L ρ` is a subquotient of
`Ind_B^G(ξ')` over `Ω'`, where `ξ'` is `ξ` followed by `Ω → Ω'`. -/
theorem UnramifiedChart.isSubquotientOf_principalSeries_scalarExtension
    (c : UnramifiedChart σ p n) {L Ω Ω' : Type*} [Field L] [Field Ω] [Field Ω'] [Algebra L Ω]
    [Algebra L Ω'] [Algebra Ω Ω'] [IsScalarTower L Ω Ω'] {V : Type*} [AddCommGroup V]
    [Module L V] {ρ : Representation L (LocalPoints σ p) V} {ξ : c.torus →* Ωˣ}
    (h : IsSubquotientOf (c.principalSeries ξ).representation (scalarExtension Ω ρ)) :
    IsSubquotientOf
      (c.principalSeries ((Units.map (algebraMap Ω Ω').toMonoidHom).comp ξ)).representation
      (scalarExtension Ω' ρ) :=
  IsSubquotientOf.smoothInduced_scalarExtension (P := c.borel) (σ := c.borelLine ξ)
    (σ' := c.borelLine ((Units.map (algebraMap Ω Ω').toMonoidHom).comp ξ))
    (fun q x => by
      rw [UnramifiedChart.borelLine_apply, UnramifiedChart.borelLine_apply, map_mul]
      rfl) h

end PrincipalSeries

end Langlands.Shimura.KottwitzUnramified
