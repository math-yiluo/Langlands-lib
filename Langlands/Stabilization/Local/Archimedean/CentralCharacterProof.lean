import Langlands.Stabilization.Local.Archimedean.ArthurCoefficientEnveloping
import Langlands.Stabilization.Local.Archimedean.CentralCharacter
import Langlands.Stabilization.Local.Archimedean.HarishChandraMapProof

/-! # The central-character variant of Arthur's symbol: proof

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.8, at the level
of Lie algebras. The theorem `centralCharacterVariant` proves `CentralCharacterVariantStatement`
from `harishChandraMap_isomorphism` (Harish-Chandra's isomorphism `Γ_σ`, IX.1.5).

* Since `Γ_σ` is injective and the `Y_k ⊗ B_l` form a basis of `Sym(𝔮) ⊗ Sym(𝔥)`, the symbol of
  an expansion of `V` is `Φ (Γ_σ⁻¹ V)` with `Φ (y ⊗ S) = c^G_M(y) S` (`arthurSymbol_eq`). If a
  linear map `g` of `U(𝔤)` satisfies `g ∘ Γ_σ = Γ_σ ∘ (1 ⊗ f)`, the symbol of `g V` is `f` of the
  symbol of `V` (`arthurSymbol_eq_of_intertwine`).
* On the abelian `𝔥` the symmetrization `Sym(𝔥) → U(𝔤)` is the product map, an algebra
  homomorphism by `abelianEnveloping_mul` and `abelianEnveloping_algebraMap`.
* Left multiplication by `H + t`, `H ∈ 𝔥` central, and the shift `X ↦ X + κ(X)` by a character
  commute with the operators `R_{σ X} - L_X`, `X ∈ 𝔮`, and are intertwined by the symmetrization
  with `H + t` and `H ↦ H + κ(H)` on `Sym(𝔥)` (`central_intertwine`,
  `characterShift_intertwine`). -/

noncomputable section

set_option autoImplicit false

open LieModule TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

namespace CentralCharacterVariant

section Intertwining

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- `Γ_σ (y ⊗ S)` is the operator of `y` applied to the symmetrization of `S`. -/
theorem symmetricHarishChandraMap_tmul' (σ : L →ₗ[ℂ] L)
    (y : symmetricTensors (rootSubmodule H)) (S : SymmetricAlgebra ℂ H) :
    symmetricHarishChandraMap H σ (y ⊗ₜ S) =
      twistedCommutatorAlgebra H σ (y : TensorAlgebra ℂ (rootSubmodule H))
        (cartanEnveloping H S) := by
  simp [symmetricHarishChandraMap, harishChandraMap]

/-- A linear endomorphism of `U(𝔤)` commuting with the operators `R_{σ X} - L_X`, `X ∈ 𝔮`,
commutes with their extension to the tensor algebra of `𝔮`. -/
theorem twistedCommutatorAlgebra_comm (σ : L →ₗ[ℂ] L) (g : U →ₗ[ℂ] U)
    (hg : ∀ x : rootSubmodule H,
      g ∘ₗ twistedCommutator σ (x : L) = twistedCommutator σ (x : L) ∘ₗ g)
    (T : TensorAlgebra ℂ (rootSubmodule H)) :
    g ∘ₗ twistedCommutatorAlgebra H σ T = twistedCommutatorAlgebra H σ T ∘ₗ g := by
  induction T using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    ext u
    simp [Module.algebraMap_end_apply]
  | ι x =>
    simp only [twistedCommutatorAlgebra, TensorAlgebra.lift_ι_apply, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact hg x
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb,
      LinearMap.comp_assoc]
  | add a b ha hb =>
    rw [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- If `g` commutes with the operators `R_{σ X} - L_X`, `X ∈ 𝔮`, and `g ∘ sym = sym ∘ f` on
`Sym(𝔥)`, then `g ∘ Γ_σ = Γ_σ ∘ (1 ⊗ f)`. -/
theorem symmetricHarishChandraMap_intertwine (σ : L →ₗ[ℂ] L) (g : U →ₗ[ℂ] U)
    (f : SymmetricAlgebra ℂ H →ₗ[ℂ] SymmetricAlgebra ℂ H)
    (hg : ∀ x : rootSubmodule H,
      g ∘ₗ twistedCommutator σ (x : L) = twistedCommutator σ (x : L) ∘ₗ g)
    (hf : ∀ S, g (cartanEnveloping H S) = cartanEnveloping H (f S)) :
    g ∘ₗ symmetricHarishChandraMap H σ =
      symmetricHarishChandraMap H σ ∘ₗ TensorProduct.map LinearMap.id f := by
  apply TensorProduct.ext'
  intro y S
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    symmetricHarishChandraMap_tmul', symmetricHarishChandraMap_tmul', ← hf,
    ← LinearMap.comp_apply g, twistedCommutatorAlgebra_comm σ g hg, LinearMap.comp_apply]

end Intertwining

section Symbol

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ιY ιB : Type v} (D : RealLeviDatum L H E) (ν : D.A →ₗ[ℂ] ℂ)
  (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
  (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H))

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The linear form `Y_k ↦ c^G_M(Y_k)` on the symmetric tensors of `𝔮`. -/
def arthurForm : symmetricTensors (rootSubmodule H) →ₗ[ℂ] ℂ :=
  Y.constr ℂ fun k =>
    D.arthurConstant ν (rootTensorEnveloping H (Y k : TensorAlgebra ℂ (rootSubmodule H)))

/-- The linear map `Φ : Sym(𝔮) ⊗ Sym(𝔥) → Sym(𝔥)`, `Y_k ⊗ S ↦ c^G_M(Y_k) S`. -/
def arthurContraction :
    symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ] SymmetricAlgebra ℂ H :=
  (TensorProduct.lid ℂ (SymmetricAlgebra ℂ H)).toLinearMap ∘ₗ
    TensorProduct.map (arthurForm D ν Y) LinearMap.id

/-- `Φ (y ⊗ S) = c^G_M(y) S`. -/
theorem arthurContraction_tmul (y : symmetricTensors (rootSubmodule H))
    (S : SymmetricAlgebra ℂ H) :
    arthurContraction D ν Y (y ⊗ₜ S) = arthurForm D ν Y y • S := by
  simp [arthurContraction]

/-- `Φ ∘ (1 ⊗ f) = f ∘ Φ` for every linear endomorphism `f` of `Sym(𝔥)`. -/
theorem arthurContraction_comp_map (f : SymmetricAlgebra ℂ H →ₗ[ℂ] SymmetricAlgebra ℂ H) :
    arthurContraction D ν Y ∘ₗ TensorProduct.map LinearMap.id f =
      f ∘ₗ arthurContraction D ν Y := by
  apply TensorProduct.ext'
  intro y S
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    arthurContraction_tmul, arthurContraction_tmul, map_smul]

/-- The symbol of `a` is `Φ` of the element of `Sym(𝔮) ⊗ Sym(𝔥)` with coordinates `a`. -/
theorem arthurSymbol_eq (a : ιY × ιB →₀ ℂ) :
    D.arthurSymbol ν Y B a = arthurContraction D ν Y ((Y.tensorProduct B).repr.symm a) := by
  rw [Module.Basis.repr_symm_apply, Finsupp.apply_linearCombination,
    Finsupp.linearCombination_apply, RealLeviDatum.arthurSymbol]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Function.comp_apply, Module.Basis.tensorProduct_apply', arthurContraction_tmul,
    arthurForm, Module.Basis.constr_basis, smul_smul]

variable {Y B}

/-- `Γ_σ` of the element with coordinates `a` is the element expanded by `a`. -/
theorem symmetricHarishChandraMap_repr_symm (σ : L →ₗ[ℂ] L) (a : ιY × ιB →₀ ℂ) :
    symmetricHarishChandraMap H σ ((Y.tensorProduct B).repr.symm a) =
      Finsupp.linearCombination ℂ
        (fun p : ιY × ιB => symmetricHarishChandraMap H σ (Y p.1 ⊗ₜ B p.2)) a := by
  have hfun : (⇑(symmetricHarishChandraMap H σ) ∘ ⇑(Y.tensorProduct B)) =
      fun p : ιY × ιB => symmetricHarishChandraMap H σ (Y p.1 ⊗ₜ B p.2) :=
    funext fun p => by rw [Function.comp_apply, Module.Basis.tensorProduct_apply']
  rw [Module.Basis.repr_symm_apply, Finsupp.apply_linearCombination, hfun]

/-- `a` is an expansion of `V` exactly when `Γ_σ` maps the element with coordinates `a` to
`V`. -/
theorem isHarishChandraExpansion_iff (σ : L →ₗ[ℂ] L) (V : U) (a : ιY × ιB →₀ ℂ) :
    IsHarishChandraExpansion H σ Y B V a ↔
      symmetricHarishChandraMap H σ ((Y.tensorProduct B).repr.symm a) = V := by
  rw [IsHarishChandraExpansion, symmetricHarishChandraMap_repr_symm]

variable (Y B)

/-- Step 0 of the proof: if `g ∘ Γ_σ = Γ_σ ∘ (1 ⊗ f)` and `Γ_σ` is injective, the symbol of the
expansion of `g V` is `f` of the symbol of the expansion of `V`. -/
theorem arthurSymbol_eq_of_intertwine (σ : L →ₗ[ℂ] L)
    (hinj : Function.Injective (symmetricHarishChandraMap H σ)) (g : U →ₗ[ℂ] U)
    (f : SymmetricAlgebra ℂ H →ₗ[ℂ] SymmetricAlgebra ℂ H)
    (hgf : g ∘ₗ symmetricHarishChandraMap H σ =
      symmetricHarishChandraMap H σ ∘ₗ TensorProduct.map LinearMap.id f)
    {V V' : U} (hV : g V = V') {a a' : ιY × ιB →₀ ℂ}
    (ha : IsHarishChandraExpansion H σ Y B V a)
    (ha' : IsHarishChandraExpansion H σ Y B V' a') :
    D.arthurSymbol ν Y B a' = f (D.arthurSymbol ν Y B a) := by
  rw [isHarishChandraExpansion_iff] at ha ha'
  have hx : (Y.tensorProduct B).repr.symm a' =
      TensorProduct.map LinearMap.id f ((Y.tensorProduct B).repr.symm a) := by
    apply hinj
    rw [ha', ← LinearMap.comp_apply (symmetricHarishChandraMap H σ), ← hgf,
      LinearMap.comp_apply, ha, hV]
  rw [arthurSymbol_eq, arthurSymbol_eq, hx, ← LinearMap.comp_apply (arthurContraction D ν Y),
    arthurContraction_comp_map, LinearMap.comp_apply]

end Symbol

section Central

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- Multiplication by `c + t`, for `c ∈ 𝔥` central in `𝔤`, intertwines `Γ_σ` with
`1 ⊗ (c + t)`. -/
theorem central_intertwine (hH : IsLieAbelian H) (σ : L →ₗ[ℂ] L) (c : H)
    (hc : ∀ y : L, ⁅y, (c : L)⁆ = 0) (t : ℂ) :
    LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ (c : L) + algebraMap ℂ U t) ∘ₗ
        symmetricHarishChandraMap H σ =
      symmetricHarishChandraMap H σ ∘ₗ TensorProduct.map LinearMap.id
        (LinearMap.mulLeft ℂ
          (SymmetricAlgebra.ι ℂ H c + algebraMap ℂ (SymmetricAlgebra ℂ H) t)) := by
  set w : U := UniversalEnvelopingAlgebra.ι ℂ (c : L) + algebraMap ℂ U t with hw
  have hcomm : ∀ y : L, Commute (UniversalEnvelopingAlgebra.ι ℂ y) w := by
    intro y
    refine Commute.add_right ?_ (Algebra.commute_algebraMap_right t _)
    exact commute_ι_of_lie_eq_zero (hc y)
  refine symmetricHarishChandraMap_intertwine σ _ _ (fun x => ?_) (fun S => ?_)
  · ext u
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, twistedCommutator_apply]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, (hcomm (x : L)).eq]
  · rw [show cartanEnveloping H = abelianEnveloping H from rfl,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, abelianEnveloping_mul hH, map_add,
      abelianEnveloping_ι hH, abelianEnveloping_algebraMap hH]

end Central

section Character

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- `characterShift κ` maps `X ∈ 𝔤` to `X + κ(X)`. -/
theorem characterShift_ι (κ : L →ₗ⁅ℂ⁆ ℂ) (x : L) :
    characterShift κ (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ x + algebraMap ℂ U (κ x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ (characterTranslate κ) x

/-- `cartanShift H κ` maps `H ∈ 𝔥` to `H + κ(H)`. -/
theorem cartanShift_ι (κ : L →ₗ[ℂ] ℂ) (h : H) :
    cartanShift H κ (SymmetricAlgebra.ι ℂ H h) =
      SymmetricAlgebra.ι ℂ H h + algebraMap ℂ (SymmetricAlgebra ℂ H) (κ h) := by
  simp [cartanShift]
  rfl

/-- A character of `𝔤` vanishes on the nonzero weight spaces of `𝔥`. -/
theorem character_eq_zero_of_mem_rootSubmodule (κ : L →ₗ⁅ℂ⁆ ℂ) {x : L}
    (hx : x ∈ rootSubmodule H) : κ x = 0 := by
  have hle : rootSubmodule H ≤ LinearMap.ker (κ : L →ₗ[ℂ] ℂ) := by
    refine iSup₂_le fun χ hχ => ?_
    intro y hy
    obtain ⟨h, hh⟩ := Function.ne_iff.mp hχ
    have hy' : ⁅h, y⁆ = χ h • y := (mem_weightSpace χ y).mp hy h
    rw [LieSubalgebra.coe_bracket_of_module] at hy'
    have hκ : κ ⁅(h : L), y⁆ = 0 := by
      rw [LieHom.map_lie, Ring.lie_def, mul_comm, sub_self]
    rw [hy', map_smul] at hκ
    rw [LinearMap.mem_ker]
    exact (smul_eq_zero.mp hκ).resolve_left hh
  exact hle hx

/-- On an abelian `𝔥`, `X ↦ X + κ(X)` on `U(𝔤)` and `H ↦ H + κ(H)` on `Sym(𝔥)` are
intertwined by the symmetrization. -/
theorem characterShift_cartanEnveloping (hH : IsLieAbelian H) (κ : L →ₗ⁅ℂ⁆ ℂ)
    (S : SymmetricAlgebra ℂ H) :
    characterShift κ (cartanEnveloping H S) =
      cartanEnveloping H (cartanShift H (κ : L →ₗ[ℂ] ℂ) S) := by
  rw [show cartanEnveloping H = abelianEnveloping H from rfl]
  induction S using SymmetricAlgebra.induction with
  | algebraMap r => simp only [abelianEnveloping_algebraMap hH, AlgHom.commutes]
  | ι h =>
    rw [abelianEnveloping_ι hH, characterShift_ι, cartanShift_ι, map_add,
      abelianEnveloping_ι hH, abelianEnveloping_algebraMap hH]
    rfl
  | mul a b ha hb => simp only [map_mul, abelianEnveloping_mul hH, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The shift by a character intertwines `Γ_σ` with `1 ⊗` `cartanShift H κ`, when `σ` preserves
`𝔮`. -/
theorem characterShift_intertwine (hH : IsLieAbelian H) (σ : L →ₗ[ℂ] L)
    (hσ : ∀ x ∈ rootSubmodule H, σ x ∈ rootSubmodule H) (κ : L →ₗ⁅ℂ⁆ ℂ) :
    (characterShift κ).toLinearMap ∘ₗ symmetricHarishChandraMap H σ =
      symmetricHarishChandraMap H σ ∘ₗ TensorProduct.map LinearMap.id
        (cartanShift H (κ : L →ₗ[ℂ] ℂ)).toLinearMap := by
  refine symmetricHarishChandraMap_intertwine σ _ _ (fun x => ?_) (fun S => ?_)
  · have h1 : κ (x : L) = 0 := character_eq_zero_of_mem_rootSubmodule κ x.2
    have h2 : κ (σ x) = 0 := character_eq_zero_of_mem_rootSubmodule κ (hσ x x.2)
    ext u
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, twistedCommutator_apply, map_sub,
      map_mul, characterShift_ι, h1, h2, map_zero, add_zero]
  · exact characterShift_cartanEnveloping hH κ S

end Character

end CentralCharacterVariant

open CentralCharacterVariant

/-- Mœglin–Waldspurger IX.1.8 at the level of Lie algebras: multiplication by `H + t`, `H ∈ 𝔥`
central, multiplies the symbol by `H + t`. -/
theorem arthurSymbol_central_mul : CentralSymbolStatement.{v} := by
  intro L _ _ _ H hH E _ _ _ D ν σ hσ ιY ιB Y B c hc t V a a' ha ha'
  obtain ⟨-, -, hbij⟩ := harishChandraMap_isomorphism L H hH σ hσ
  exact arthurSymbol_eq_of_intertwine D ν Y B _ hbij.1 _ _
    (central_intertwine hH.isLieAbelian _ c hc t) rfl ha ha'

/-- Mœglin–Waldspurger IX.1.8 at the level of Lie algebras: the class of the symbol modulo
`I_μ` depends only on the class of the element modulo the ideal generated by the `H + μ(H)`. -/
theorem arthurSymbol_sub_mem_centralCharacterIdeal : CentralCharacterStatement.{v} := by
  intro L _ _ _ H hH E _ _ _ D ν σ hσ ιY ιB Y B C hC μ V₁ V₂ a₁ a₂ ha₁ ha₂ hV
  obtain ⟨-, -, hbij⟩ := harishChandraMap_isomorphism L H hH σ hσ
  set Γ := symmetricHarishChandraMap H σ.toLieHom.toLinearMap with hΓ
  let e := LinearEquiv.ofBijective Γ hbij
  have hsymb : ∀ (V : UniversalEnvelopingAlgebra ℂ L) (a : ιY × ιB →₀ ℂ),
      IsHarishChandraExpansion H σ.toLieHom.toLinearMap Y B V a →
        D.arthurSymbol ν Y B a = arthurContraction D ν Y (e.symm V) := by
    intro V a ha
    rw [isHarishChandraExpansion_iff] at ha
    rw [arthurSymbol_eq, ← ha]
    congr 1
    exact (e.symm_apply_apply _).symm
  rw [hsymb _ _ ha₁, hsymb _ _ ha₂, ← map_sub, ← map_sub]
  suffices hJ : ∀ v ∈ envelopingCharacterIdeal H C μ,
      arthurContraction D ν Y (e.symm v) ∈ centralCharacterIdeal H C μ from hJ _ hV
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨c, u⟩, rfl⟩ := hv
    have hgf := central_intertwine hH.isLieAbelian σ.toLieHom.toLinearMap (c : H)
      (hC c c.2) (μ c)
    have he : e.symm ((UniversalEnvelopingAlgebra.ι ℂ ((c : H) : L) +
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (μ c)) * u) =
        TensorProduct.map LinearMap.id (LinearMap.mulLeft ℂ
          (SymmetricAlgebra.ι ℂ H (c : H) +
            algebraMap ℂ (SymmetricAlgebra ℂ H) (μ c))) (e.symm u) := by
      rw [LinearEquiv.symm_apply_eq]
      change _ = Γ _
      rw [← LinearMap.comp_apply Γ, hΓ, ← hgf, LinearMap.comp_apply, LinearMap.mulLeft_apply]
      congr 1
      exact (e.apply_symm_apply u).symm
    rw [he, ← LinearMap.comp_apply (arthurContraction D ν Y), arthurContraction_comp_map,
      LinearMap.comp_apply, LinearMap.mulLeft_apply]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul, map_smul]
    exact Submodule.smul_of_tower_mem _ r hx

/-- Mœglin–Waldspurger IX.1.8 at the level of Lie algebras: the shift `X ↦ X + κ(X)` by a
character of `𝔤` acts on the symbol by `H ↦ H + κ(H)`. -/
theorem arthurSymbol_characterShift : CharacterShiftStatement.{v} := by
  intro L _ _ _ H hH E _ _ _ D ν σ hσ ιY ιB Y B κ V a a' ha ha'
  obtain ⟨hroot, -, hbij⟩ := harishChandraMap_isomorphism L H hH σ hσ
  exact arthurSymbol_eq_of_intertwine D ν Y B _ hbij.1 _ _
    (characterShift_intertwine hH.isLieAbelian _ hroot κ) rfl ha ha'

/-- Mœglin–Waldspurger IX.1.8, the central-character variant, at the level of Lie algebras. -/
theorem centralCharacterVariant : CentralCharacterVariantStatement.{v} :=
  ⟨arthurSymbol_central_mul, arthurSymbol_sub_mem_centralCharacterIdeal,
    arthurSymbol_characterShift⟩

end Langlands.Stabilization.Local.Archimedean
