import Langlands.Stabilization.Local.Archimedean.HarishChandraPolyPreimage
import Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficients

/-! # The coefficients of `Γ_σ` as polynomials in `(σ - 1)⁻¹`

Let `𝔥` be a split Cartan subalgebra and `𝔮` the sum of its root spaces. If `C` is an
endomorphism of `𝔮` with `(σ - 1) C = 1`, then `R_{σ x} - L_x` at `x = C y` is `R_y - ad_{C y}`,
so `Γ_σ ∘ (Tens(C) ⊗ 1)` is the map `Γ_C` of `HarishChandraPolyPreimage`. Transporting the
polynomial preimages of `Γ_C`, every `V ∈ U(𝔤)` is `Γ_σ(W(C))` for a polynomial family `W`.
When `Γ_σ` is injective on `Sym(𝔮) ⊗ Sym(𝔥)`, each expansion coefficient of `V` is therefore
the value at `C` of a polynomial function on `End(𝔮)` that depends neither on `σ` nor on `C`. -/

noncomputable section

set_option autoImplicit false

open TensorProduct Langlands.Algebra Langlands.Algebra.UniversalEnveloping LieModule

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v w

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ (L := L)

section Transport

variable (H : LieSubalgebra ℂ L) (Q : Submodule ℂ L)

/-- The algebra endomorphism `Tens(C)` of the tensor algebra induced by `C ∈ End(Q)`. -/
def tensMap (C : Module.End ℂ Q) : TensorAlgebra ℂ Q →ₐ[ℂ] TensorAlgebra ℂ Q :=
  TensorAlgebra.lift ℂ (TensorAlgebra.ι ℂ ∘ₗ C)

@[simp] theorem tensMap_ι (C : Module.End ℂ Q) (y : Q) :
    tensMap Q C (TensorAlgebra.ι ℂ y) = TensorAlgebra.ι ℂ (C y) := by
  simp [tensMap, TensorAlgebra.lift_ι_apply]

theorem tensMap_mem_symmetricTensors (C : Module.End ℂ Q) {t : TensorAlgebra ℂ Q}
    (ht : t ∈ symmetricTensors Q) : tensMap Q C t ∈ symmetricTensors Q := by
  suffices symmetricTensors Q ≤ (symmetricTensors Q).comap (tensMap Q C).toLinearMap from this ht
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨y, p⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow,
    tensMap_ι]
  exact Submodule.subset_span ⟨(C y, p), rfl⟩

/-- The restriction of `Tens(C)` to the symmetric tensors. -/
def symTensMap (C : Module.End ℂ Q) : symmetricTensors Q →ₗ[ℂ] symmetricTensors Q :=
  (tensMap Q C).toLinearMap.restrict fun _ ht => tensMap_mem_symmetricTensors Q C ht

@[simp] theorem coe_symTensMap (C : Module.End ℂ Q) (t : symmetricTensors Q) :
    (symTensMap Q C t : TensorAlgebra ℂ Q) = tensMap Q C t := rfl

theorem lift_comp_tensMap (φ : Q →ₗ[ℂ] Module.End ℂ U) (C : Module.End ℂ Q) :
    (TensorAlgebra.lift ℂ φ).comp (tensMap Q C) = TensorAlgebra.lift ℂ (φ ∘ₗ C) := by
  apply TensorAlgebra.hom_ext
  ext y
  simp [TensorAlgebra.lift_ι_apply]

theorem hcSymMapOf_symTensMap (φ : Q →ₗ[ℂ] Module.End ℂ U) (C : Module.End ℂ Q)
    (s : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H) :
    hcSymMapOf H Q φ (TensorProduct.map (symTensMap Q C) LinearMap.id s) =
      hcSymMapOf H Q (φ ∘ₗ C) s := by
  induction s using TensorProduct.inductionOn with
  | tmul t m =>
    simp only [hcSymMapOf, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      Submodule.subtype_apply, LinearMap.id_coe, id_eq, hcMapOf_tmul, coe_symTensMap]
    rw [← AlgHom.comp_apply, lift_comp_tensMap]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- If `σ(C y) - C y = y` for all `y ∈ 𝔮`, then `R_{σ x} - L_x` at `x = C y` is
`R_y - ad_{C y}`. -/
theorem twistedCommutator_comp_eq (σ : L →ₗ[ℂ] L) (C : Module.End ℂ Q)
    (hC : ∀ y : Q, σ (C y : L) - (C y : L) = y) :
    (twistedCommutator σ ∘ₗ Q.subtype) ∘ₗ C = hcOperator Q (Q.subtype ∘ₗ C) := by
  ext y u
  have h := hC y
  have hσ : σ (C y : L) = (y : L) + (C y : L) := by rw [← h]; abel
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, twistedCommutator,
    LinearMap.sub_apply, LinearMap.mul_apply', hσ, map_add, hcOperator_apply]
  simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    LieHom.coe_toLinearMap]
  abel

/-- The transported family `W(C) = (Tens(C) ⊗ 1)(u(C))`. -/
def transportFamily (u : Module.End ℂ Q → symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H)
    (C : Module.End ℂ Q) : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H :=
  TensorProduct.map (symTensMap Q C) LinearMap.id (u C)

theorem symmetricHarishChandraMap_transportFamily (σ : L →ₗ[ℂ] L)
    (u : Module.End ℂ (rootSubmodule H) →
      symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H)
    (C : Module.End ℂ (rootSubmodule H))
    (hC : ∀ y : rootSubmodule H, σ (C y : L) - (C y : L) = y) :
    symmetricHarishChandraMap H σ (transportFamily H (rootSubmodule H) u C) =
      hcFamilyMap H (rootSubmodule H) C (u C) := by
  rw [symmetricHarishChandraMap_eq_hcSymMapOf, transportFamily, hcSymMapOf_symTensMap,
    twistedCommutator_comp_eq _ σ C hC]

variable [FiniteDimensional ℂ L]

theorem tensMap_mem_polyFamilies (t : TensorAlgebra ℂ Q) :
    (fun C : Module.End ℂ Q => tensMap Q C t) ∈
      polyFamilies ℂ (Module.End ℂ Q) (TensorAlgebra ℂ Q) := by
  induction t using TensorAlgebra.induction with
  | algebraMap r => simpa using const_mem_polyFamilies (algebraMap ℂ (TensorAlgebra ℂ Q) r)
  | ι y =>
    simpa using comp_mem_polyFamilies (TensorAlgebra.ι ℂ)
      (linearMap_mem_polyFamilies (LinearMap.applyₗ (R := ℂ) (M := Q) (M₂ := Q) y))
  | mul a b ha hb => simpa using bilin_mem_polyFamilies (LinearMap.mul ℂ _) ha hb
  | add a b ha hb =>
    convert Submodule.add_mem _ ha hb using 1
    funext C
    simp

theorem symTensMap_mem_polyFamilies (t : symmetricTensors Q) :
    (fun C : Module.End ℂ Q => symTensMap Q C t) ∈
      polyFamilies ℂ (Module.End ℂ Q) (symmetricTensors Q) := by
  obtain ⟨g, hg, hgt⟩ := exists_polyFamilies_subtype (W := symmetricTensors Q)
    (tensMap_mem_polyFamilies Q (t : TensorAlgebra ℂ Q))
    (fun C => tensMap_mem_symmetricTensors Q C t.2)
  convert hg using 1
  funext C
  exact Subtype.ext (hgt C).symm

theorem map_symTensMap_mem_polyFamilies (s : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H) :
    (fun C : Module.End ℂ Q => TensorProduct.map (symTensMap Q C) LinearMap.id s) ∈
      polyFamilies ℂ (Module.End ℂ Q) (symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H) := by
  induction s using TensorProduct.inductionOn with
  | tmul t m =>
    simpa using comp_mem_polyFamilies ((TensorProduct.mk ℂ _ _).flip m)
      (symTensMap_mem_polyFamilies Q t)
  | add a b ha hb =>
    convert Submodule.add_mem _ ha hb using 1
    funext C
    simp

theorem transportFamily_mem_polyFamilies
    {u : Module.End ℂ Q → symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H}
    (hu : u ∈ polyFamilies ℂ (Module.End ℂ Q) _) :
    transportFamily H Q u ∈ polyFamilies ℂ (Module.End ℂ Q) _ := by
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, hp, s, rfl⟩ := hf
    convert polySmul_mem_polyFamilies hp (map_symTensMap_mem_polyFamilies H Q s) using 1
    funext C
    simp [transportFamily]
  | zero =>
    have h0 : transportFamily H Q 0 = 0 := by
      funext C
      simp [transportFamily]
    rw [h0]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    funext C
    simp [transportFamily]
  | smul c f _ hf =>
    convert Submodule.smul_mem _ c hf using 1
    funext C
    simp [transportFamily]

end Transport

section Expansion

variable {H : LieSubalgebra ℂ L}

/-- The rootSubmodule `𝔮` and `𝔥` together span `𝔤`. -/
theorem span_rootSubmodule_union_eq_top (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) :
    Submodule.span ℂ ((rootSubmodule H : Set L) ∪ (H : Set L)) = ⊤ := by
  rw [Submodule.span_union, Submodule.span_eq]
  have hHs : Submodule.span ℂ (H : Set L) = H.toSubmodule := Submodule.span_eq H.toSubmodule
  rw [hHs, eq_top_iff]
  have htop : (⊤ : Submodule ℂ L) = ⨆ χ : H → ℂ, (weightSpace L χ : Submodule ℂ L) := by
    rw [← LieSubmodule.iSup_toSubmodule, hH.iSup_weightSpace_eq_top,
      LieSubmodule.top_toSubmodule]
  rw [htop]
  refine iSup_le fun χ => ?_
  by_cases hχ : χ = 0
  · subst hχ
    rw [hH.weightSpace_zero]
    exact le_sup_right
  · exact le_sup_of_le_left (le_iSup₂_of_le χ hχ le_rfl)

/-- For an injective `Γ_σ`, the coefficients of an expansion of `Γ_σ(w)` are the coordinates of
`w` in the basis `Y ⊗ B`. -/
theorem eq_repr_of_isHarishChandraExpansion {ιY ιB : Type w} (σ : L →ₗ[ℂ] L)
    (hinj : Function.Injective (symmetricHarishChandraMap H σ))
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) {V : U}
    {s : symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H}
    (hs : symmetricHarishChandraMap H σ s = V) {a : ιY × ιB →₀ ℂ}
    (ha : IsHarishChandraExpansion H σ Y B V a) : a = (Y.tensorProduct B).repr s := by
  have hlc : symmetricHarishChandraMap H σ
      (Finsupp.linearCombination ℂ (Y.tensorProduct B) a) = V := by
    have hfun : (⇑(symmetricHarishChandraMap H σ) ∘ ⇑(Y.tensorProduct B)) =
        fun p => symmetricHarishChandraMap H σ (Y p.1 ⊗ₜ B p.2) := by
      funext p
      simp [Module.Basis.tensorProduct_apply']
    rw [Finsupp.apply_linearCombination, hfun]
    exact ha
  have := hinj (hlc.trans hs.symm)
  rw [← this, Module.Basis.repr_linearCombination]

variable [FiniteDimensional ℂ L]

/-- The expansion coefficients of `V` are polynomials in `(σ - 1)⁻¹`: there is a polynomial
function `P` on `End(𝔮)` such that `a(k, l) = P(C)` for every expansion `a` of `V` through an
injective `Γ_σ` and every `C` with `(σ - 1) C = 1` on `𝔮`. -/
theorem exists_polyFunction_coeff (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    {ιY ιB : Type w} (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (V : U) (k : ιY) (l : ιB) :
    ∃ P ∈ polyFunctions ℂ (Module.End ℂ (rootSubmodule H)),
      ∀ σ : L →ₗ[ℂ] L, Function.Injective (symmetricHarishChandraMap H σ) →
        ∀ C : Module.End ℂ (rootSubmodule H), (∀ y, σ (C y : L) - (C y : L) = y) →
          ∀ a : ιY × ιB →₀ ℂ, IsHarishChandraExpansion H σ Y B V a → a (k, l) = P C := by
  obtain ⟨u, hu, huV⟩ := exists_polyFamily_preimage H (rootSubmodule H)
    (span_rootSubmodule_union_eq_top hH) V
  refine ⟨fun C => (Y.tensorProduct B).repr (transportFamily H _ u C) (k, l),
    mem_polyFunctions_of_mem_polyFamilies (comp_mem_polyFamilies
      ((Finsupp.lapply (k, l)) ∘ₗ (Y.tensorProduct B).repr.toLinearMap)
      (transportFamily_mem_polyFamilies H _ hu)), ?_⟩
  intro σ hinj C hC a ha
  have hs := (symmetricHarishChandraMap_transportFamily H σ u C hC).trans (huV C)
  rw [eq_repr_of_isHarishChandraExpansion σ hinj Y B hs ha]

end Expansion

end Langlands.Stabilization.Local.Archimedean
