import Langlands.Algebra.EnvelopingFixedWeightDecomposition
import Langlands.Algebra.LieEnvelopingEquiv

/-! # Extending coinduced maps in an adapted PBW basis -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.UniversalEnveloping

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w z

variable {k : Type u} [Field k] {𝔮 : Type v} [LieRing 𝔮] [LieAlgebra k 𝔮]
  {𝔤 : Type w} [LieRing 𝔤] [LieAlgebra k 𝔤]
  {E : Type z} [AddCommGroup E] [Module k E]

local notation "U" => UniversalEnvelopingAlgebra k

/-- The products of powers of the complementary Lie basis, in its given order. -/
def complementaryPBWMonomial {r : ℕ} (a : Fin r → 𝔤) (e : Fin r → ℕ) : U 𝔤 :=
  (List.ofFn fun i => ι k (a i) ^ e i).prod

theorem map_complementaryPBWMonomial {𝔤' : Type*} [LieRing 𝔤'] [LieAlgebra k 𝔤']
    (j : 𝔤 →ₗ⁅k⁆ 𝔤') {r : ℕ} (a : Fin r → 𝔤) (e : Fin r → ℕ) :
    LieEnvelopingEquiv.map j (complementaryPBWMonomial a e) =
      complementaryPBWMonomial (fun i => j (a i)) e := by
  simp only [complementaryPBWMonomial, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply, map_pow, LieEnvelopingEquiv.map_generator]

variable {m r : ℕ} (j : 𝔮 →ₗ⁅k⁆ 𝔤) (b : Module.Basis (Fin m) k 𝔮)
  (a : Fin r → 𝔤) (c : Module.Basis (Fin (m + r)) k 𝔤)

theorem orderedPBWBasisOf_append_of_adapted
    (hc₁ : ∀ i, c (Fin.castAdd r i) = j (b i)) (hc₂ : ∀ i, c (Fin.natAdd m i) = a i)
    (f : Fin m → ℕ) (g : Fin r → ℕ) :
    orderedPBWBasisOf c (Fin.append f g) =
      LieEnvelopingEquiv.map j (orderedPBWBasisOf b f) * complementaryPBWMonomial a g := by
  rw [orderedPBWBasisOf_apply, orderedPBWMonomial, List.ofFn_add, List.prod_append]
  rw [orderedPBWBasisOf_apply, orderedPBWMonomial, map_list_prod, List.map_ofFn]
  apply congrArg₂ (· * ·)
  · apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    change ι k (c (Fin.castAdd r i)) ^ Fin.append f g (Fin.castAdd r i) =
      LieEnvelopingEquiv.map j (ι k (b i) ^ f i)
    rw [Fin.append_left, hc₁, map_pow, LieEnvelopingEquiv.map_generator]
  · simp only [complementaryPBWMonomial, Fin.append_right, hc₂]

/-- The space of linear maps on `U(𝔤)` equivariant for left multiplication by `U(𝔮)`. -/
def leftEquivariantMaps (j : 𝔮 →ₗ⁅k⁆ 𝔤)
    (ρ : UniversalEnvelopingAlgebra k 𝔮 →ₐ[k] Module.End k E) :
    Submodule k (UniversalEnvelopingAlgebra k 𝔤 →ₗ[k] E) where
  carrier := {f | ∀ q x, f (LieEnvelopingEquiv.map j q * x) = ρ q (f x)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    intro q x
    simp only [LinearMap.add_apply, map_add, hf q x, hg q x]
  smul_mem' t f hf := by
    intro q x
    simp only [LinearMap.smul_apply, map_smul, hf q x]

private def extendOnPBW (b : Module.Basis (Fin m) k 𝔮) (c : Module.Basis (Fin (m + r)) k 𝔤)
    (ρ : UniversalEnvelopingAlgebra k 𝔮 →ₐ[k] Module.End k E) (F : (Fin r → ℕ) → E) :
    UniversalEnvelopingAlgebra k 𝔤 →ₗ[k] E :=
  (orderedPBWBasisOf c).constr k fun e =>
    ρ (orderedPBWBasisOf b (fun i => e (Fin.castAdd r i))) (F (fun i => e (Fin.natAdd m i)))

variable (ρ : UniversalEnvelopingAlgebra k 𝔮 →ₐ[k] Module.End k E) (F : (Fin r → ℕ) → E)

set_option maxHeartbeats 1200000 in
private theorem extendOnPBW_mul_right_factor
    (hc₁ : ∀ i, c (Fin.castAdd r i) = j (b i)) (hc₂ : ∀ i, c (Fin.natAdd m i) = a i)
    (q : U 𝔮) (g : Fin r → ℕ) :
    extendOnPBW b c ρ F (LieEnvelopingEquiv.map j q * complementaryPBWMonomial a g) =
      ρ q (F g) := by
  let e := extendOnPBW b c ρ F
  let fn := e.comp ((LinearMap.mulRight k (complementaryPBWMonomial a g)).comp
    (LieEnvelopingEquiv.map j).toLinearMap)
  let out := (LinearMap.applyₗ (R := k) (F g)).comp ρ.toLinearMap
  have he : fn = out := by
    apply (orderedPBWBasisOf b).ext
    intro f
    simp only [fn, out, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply]
    rw [← orderedPBWBasisOf_append_of_adapted j b a c hc₁ hc₂ f g]
    simp only [e, extendOnPBW, Module.Basis.constr_basis, Fin.append_left, Fin.append_right]
  simpa only [e, fn, out, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply] using LinearMap.congr_fun he q

private theorem extendOnPBW_mem_leftEquivariantMaps
    (hc₁ : ∀ i, c (Fin.castAdd r i) = j (b i)) (hc₂ : ∀ i, c (Fin.natAdd m i) = a i) :
    extendOnPBW b c ρ F ∈ leftEquivariantMaps j ρ := by
  intro q x
  let e := extendOnPBW b c ρ F
  have he : e.comp (LinearMap.mulLeft k (LieEnvelopingEquiv.map j q)) = (ρ q).comp e := by
    apply (orderedPBWBasisOf c).ext
    intro f
    let f₀ := orderedPBWBasisOf b (fun i => f (Fin.castAdd r i))
    let f₁ (i : Fin r) := f (Fin.natAdd m i)
    have hFactor : orderedPBWBasisOf c f =
        LieEnvelopingEquiv.map j f₀ * complementaryPBWMonomial a f₁ := by
      have h := orderedPBWBasisOf_append_of_adapted j b a c hc₁ hc₂
        (fun i => f (Fin.castAdd r i)) f₁
      rwa [Fin.append_castAdd_natAdd] at h
    change e (LieEnvelopingEquiv.map j q * orderedPBWBasisOf c f) =
      ρ q (e (orderedPBWBasisOf c f))
    rw [hFactor, ← mul_assoc, ← map_mul, extendOnPBW_mul_right_factor j b a c ρ F hc₁ hc₂,
      extendOnPBW_mul_right_factor j b a c ρ F hc₁ hc₂, map_mul, Module.End.mul_apply]
  exact LinearMap.congr_fun he x

/-- A left-equivariant map on the ambient enveloping algebra is uniquely
determined by arbitrary values on the complementary PBW monomials. -/
def PBWLeftCoinductionStatement : Prop :=
  ∀ (k : Type u) [Field k] (𝔮 : Type v) [LieRing 𝔮] [LieAlgebra k 𝔮]
    (𝔤 : Type w) [LieRing 𝔤] [LieAlgebra k 𝔤]
    (E : Type z) [AddCommGroup E] [Module k E]
    (m r : ℕ) (j : 𝔮 →ₗ⁅k⁆ 𝔤) (b : Module.Basis (Fin m) k 𝔮)
    (a : Fin r → 𝔤) (c : Module.Basis (Fin (m + r)) k 𝔤),
    (∀ i, c (Fin.castAdd r i) = j (b i)) →
    (∀ i, c (Fin.natAdd m i) = a i) →
    ∀ (ρ : UniversalEnvelopingAlgebra k 𝔮 →ₐ[k] Module.End k E) (F : (Fin r → ℕ) → E),
      ∃! f : leftEquivariantMaps j ρ, ∀ e, f.val (complementaryPBWMonomial a e) = F e

theorem pbwLeftCoinduction : PBWLeftCoinductionStatement.{u, v, w, z} := by
  intro k _ 𝔮 _ _ 𝔤 _ _ E _ _ m r j b a c hc₁ hc₂ ρ F
  let f : leftEquivariantMaps j ρ := ⟨extendOnPBW b c ρ F,
    extendOnPBW_mem_leftEquivariantMaps j b a c ρ F hc₁ hc₂⟩
  have hf (e : Fin r → ℕ) : f.val (complementaryPBWMonomial a e) = F e := by
    have h := extendOnPBW_mul_right_factor j b a c ρ F hc₁ hc₂ 1 e
    simpa only [map_one, one_mul, Module.End.one_apply] using h
  refine ⟨f, hf, fun g hg => ?_⟩
  apply Subtype.ext
  apply (orderedPBWBasisOf c).ext
  intro e
  let e₀ (i : Fin m) := e (Fin.castAdd r i)
  let e₁ (i : Fin r) := e (Fin.natAdd m i)
  have hFactor : orderedPBWBasisOf c e =
      LieEnvelopingEquiv.map j (orderedPBWBasisOf b e₀) * complementaryPBWMonomial a e₁ := by
    have h := orderedPBWBasisOf_append_of_adapted j b a c hc₁ hc₂ e₀ e₁
    rwa [Fin.append_castAdd_natAdd] at h
  rw [hFactor, g.property, f.property, hg, hf]

#check PBWLeftCoinductionStatement

end Langlands.Algebra.UniversalEnveloping
