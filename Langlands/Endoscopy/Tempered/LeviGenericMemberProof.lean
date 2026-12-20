import Langlands.Endoscopy.Tempered.LeviGenericMemberStatement
import Langlands.Endoscopy.Tempered.GLCycleWhittakerProof
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Whittaker functionals in finite Levi coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Whittaker FiniteTensor
open scoped TensorProduct

universe g v y h m b j x u r s t

/-- Choose a normalized test vector for a line in the dual. Evaluation at this
vector detects vanishing throughout the line. -/
private theorem line_test {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : Submodule ℂ (Module.Dual ℂ V)) (hL : Module.finrank ℂ L = 1) :
    ∃ (ω : L) (w : V), ω.val w = 1 ∧ ∀ ℓ ∈ L, ℓ w = 0 → ℓ = 0 := by
  obtain ⟨ω, hω, hspan⟩ := finrank_eq_one_iff'.mp hL
  obtain ⟨v, hv⟩ : ∃ v : V, ω.val v ≠ 0 := by
    by_contra! h
    exact hω (Subtype.ext (LinearMap.ext h))
  let w := (ω.val v)⁻¹ • v
  have hw : ω.val w = 1 := by simp [w, hv]
  refine ⟨ω, w, hw, fun ℓ hℓ hz => ?_⟩
  obtain ⟨c, hc⟩ := hspan ⟨ℓ, hℓ⟩
  have eq : c • ω.val = ℓ := congrArg Subtype.val hc
  rw [← eq, LinearMap.smul_apply, smul_eq_mul, hw, mul_one] at hz
  rw [← eq, hz, zero_smul]

section Product

variable {M : Type h} [Group M] {ι : Type b} [Fintype ι] [DecidableEq ι]
  {H : ι → Type m} [∀ i, Group (H i)]
  {V : ι → Type y} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {X : Type x} [AddCommGroup X] [Module ℂ X]

/-- Multiply the given axes one at a time inside `U`. Only the character values
are multiplied in a commutative group. -/
private theorem character_on_axes (α : M ≃* (∀ i, H i)) (U : Subgroup M) (χ : U →* ℂˣ)
    (N : ∀ i, Subgroup (H i)) (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i → U)
    (haxis : ∀ i n, α (axis i n) = Pi.mulSingle i (n : H i))
    (hχ : ∀ i n, χ (axis i n) = ψ i n) (hU : ∀ u : U, ∀ i, α u i ∈ N i) (u : U) :
    χ u = ∏ i, ψ i ⟨α u i, hU u i⟩ := by
  let n : ∀ i, N i := fun i => ⟨α u i, hU u i⟩
  have part (S : Finset ι) : ∃ v : U, α v = S.piecewise (α u) 1 ∧ χ v = ∏ i ∈ S, ψ i (n i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert i S hi ih =>
      obtain ⟨v, hv, hvχ⟩ := ih
      refine ⟨axis i (n i) * v, ?_, ?_⟩
      · rw [Subgroup.coe_mul, map_mul, haxis, hv, Finset.piecewise_insert]
        funext k
        by_cases hk : k = i
        · subst k
          simp [Finset.piecewise_eq_of_notMem _ _ _ hi, n]
        · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hk, one_mul, Function.update_of_ne hk]
      · rw [map_mul, hχ, hvχ, Finset.prod_insert hi]
  obtain ⟨v, hv, hvχ⟩ := part Finset.univ
  rw [Finset.piecewise_univ] at hv
  rwa [show v = u from Subtype.ext (α.injective hv)] at hvχ

/-- A functional with zero residual slice vanishes if every other slice is
detected by evaluation on its chosen test vector. -/
private theorem zero_of_residual_slice (r : ι) (w : ∀ i, V i)
    (Ω : Module.Dual ℂ (⨂[ℂ] i, V i))
    (hr : ∀ z, Ω (PiTensorProduct.tprod ℂ (Function.update w r z)) = 0)
    (hs : ∀ (a : ∀ i, V i) (i : ι), i ≠ r →
      Ω (PiTensorProduct.tprod ℂ (Function.update a i (w i))) = 0 →
      ∀ z, Ω (PiTensorProduct.tprod ℂ (Function.update a i z)) = 0) : Ω = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  have part (S : Finset ι) (hS : r ∉ S) :
      Ω (PiTensorProduct.tprod ℂ ((insert r S).piecewise y w)) = 0 := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.insert_empty, Finset.piecewise_singleton]; exact hr _
    | insert i S hi ih =>
      simp only [Finset.mem_insert, not_or] at hS
      rw [Finset.insert_comm, Finset.piecewise_insert]
      apply hs _ i (Ne.symm hS.1)
      have h : i ∉ insert r S := by simp [(Ne.symm hS.1), hi]
      rw [Function.update_eq_self_iff.mpr ((insert r S).piecewise_eq_of_notMem y w h).symm]
      exact ih hS.2
  have h := part (Finset.univ.erase r) (Finset.notMem_erase r _)
  rw [Finset.insert_erase (Finset.mem_univ r), Finset.piecewise_univ] at h
  exact h

omit [DecidableEq ι] in
/-- The product of the factor functionals has the prescribed equivariance. -/
private theorem product_covariance (ρ : ∀ i, Representation ℂ (H i) (V i))
    (N : ∀ i, Subgroup (H i)) (ψ : ∀ i, N i →* ℂˣ)
    (ℓ : ∀ i, functionals (N i) (ψ i) (ρ i)) (n : ∀ i, N i) :
    let F := productFunctional (fun i => (ℓ i).val)
    F.comp (external ρ (fun i => n i)) = ((∏ i, ψ i (n i) : ℂˣ) : ℂ) • F := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    external_tprod, productFunctional_tprod, LinearMap.smul_apply, smul_eq_mul, Units.coe_prod]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (ℓ i).property (n i) (y i)

/-- After choosing test vectors away from `r`, the slice at `r` is an
isomorphism onto the entire functional space of that factor. -/
private theorem residual_slice_equiv (r : ι) (α : M ≃* (∀ i, H i))
    (U : Subgroup M) (χ : U →* ℂˣ) (N : ∀ i, Subgroup (H i))
    (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i → U)
    (haxis : ∀ i n, α (axis i n) = Pi.mulSingle i (n : H i))
    (hχ : ∀ i n, χ (axis i n) = ψ i n) (hU : ∀ u : U, ∀ i, α u i ∈ N i)
    (π : Representation ℂ M X) (ρ : ∀ i, Representation ℂ (H i) (V i))
    (e : π.Equiv ((external ρ).comp α.toMonoidHom))
    (hline : ∀ i, i ≠ r → Module.finrank ℂ (functionals (N i) (ψ i) (ρ i)) = 1) :
    Nonempty (functionals U χ π ≃ₗ[ℂ] functionals (N r) (ψ r) (ρ r)) := by
  let L := fun i => functionals (N i) (ψ i) (ρ i)
  have choose_test (i : ι) : ∃ (ω : L i) (w : V i), i ≠ r →
      ω.val w = 1 ∧ ∀ ℓ ∈ L i, ℓ w = 0 → ℓ = 0 := by
    by_cases hi : i = r
    · exact ⟨0, 0, fun h => (h hi).elim⟩
    obtain ⟨ω, w, hw⟩ := line_test (L i) (hline i hi)
    exact ⟨ω, w, fun _ => hw⟩
  choose ω w hw using choose_test
  let Ω (f : functionals U χ π) : Module.Dual ℂ (⨂[ℂ] i, V i) := f.val.comp e.symm.toLinearMap
  have slice (f : functionals U χ π) (a : ∀ i, V i) (i : ι) :
      (Ω f).comp ((PiTensorProduct.tprod ℂ).toLinearMap a i) ∈ L i := by
    intro n z
    let t := PiTensorProduct.tprod ℂ (Function.update a i z)
    have hint := LinearMap.congr_fun (e.symm.isIntertwining' (axis i n : M)) t
    change e.symm (external ρ (α (axis i n)) t) = π (axis i n) (e.symm t) at hint
    rw [haxis, external_mulSingle, map_slot_tprod_update] at hint
    change f.val (e.symm (PiTensorProduct.tprod ℂ (Function.update a i (ρ i n z)))) =
      (ψ i n : ℂ) * f.val (e.symm t)
    rw [hint, f.property, hχ]
  let D : functionals U χ π →ₗ[ℂ] L r :=
    { toFun := fun f => ⟨_, slice f w r⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective D ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hz : Ω f = 0 := by
      apply zero_of_residual_slice r w
      · exact LinearMap.congr_fun (congrArg Subtype.val hf)
      · intro a i hi h
        exact LinearMap.congr_fun ((hw i hi).2 _ (slice f a i) h)
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    have h := LinearMap.congr_fun hz (e z)
    change f.val (e.symm (e z)) = 0 at h
    rwa [e.symm_apply_apply] at h
  · intro k
    let ℓ : ∀ i, L i := Function.update ω r k
    let F := productFunctional (fun i => (ℓ i).val)
    have hF : F.comp e.toLinearMap ∈ functionals U χ π := by
      intro u z
      have hint := LinearMap.congr_fun (e.isIntertwining' (u : M)) z
      change e (π u z) = external ρ (α u) (e z) at hint
      change F (e (π u z)) = (χ u : ℂ) * F (e z)
      rw [hint, character_on_axes α U χ N ψ axis haxis hχ hU u]
      exact LinearMap.congr_fun (product_covariance ρ N ψ ℓ (fun i => ⟨α u i, hU u i⟩)) (e z)
    refine ⟨⟨_, hF⟩, Subtype.ext (LinearMap.ext fun z => ?_)⟩
    change F (e (e.symm (PiTensorProduct.tprod ℂ (Function.update w r z)))) = k.val z
    rw [e.apply_symm_apply, productFunctional_tprod, Finset.prod_eq_single r]
    · simp [ℓ]
    · intro i _ hi
      simpa only [ℓ, Function.update_of_ne hi] using (hw i hi).1
    · exact fun h => (h (Finset.mem_univ r)).elim

end Product

/-- Change the group and representation coordinates in the residual factor.
The two subgroup inclusions give equivariance in opposite directions. -/
private theorem change_residual_coordinates {H : Type m} [Group H] {R : Type u} [Group R]
    {V : Type y} [AddCommGroup V] [Module ℂ V] {W : Type r} [AddCommGroup W] [Module ℂ W]
    (β : H ≃* R) (N : Subgroup H) (ψ : N →* ℂˣ) (U : Subgroup R) (χ : U →* ℂˣ)
    (axis : U →* N) (haxis : ∀ u, β (axis u) = (u : R)) (hχ : ∀ u, ψ (axis u) = χ u)
    (hN : ∀ n : N, β n ∈ U) (ρ : Representation ℂ H V) (σ : Representation ℂ R W)
    (e : ρ.Equiv (σ.comp β.toMonoidHom)) :
    Nonempty (functionals N ψ ρ ≃ₗ[ℂ] functionals U χ σ) := by
  refine ⟨(e.toLinearEquiv.dualMap.ofSubmodules (functionals U χ σ) (functionals N ψ ρ) ?_).symm⟩
  apply Submodule.ext
  intro f
  constructor
  · rintro ⟨k, hk, rfl⟩ n z
    let u : U := ⟨β n, hN n⟩
    have hu : axis u = n := Subtype.ext (β.injective (haxis u))
    have hint := LinearMap.congr_fun (e.isIntertwining' (n : H)) z
    change e (ρ n z) = σ u (e z) at hint
    change k (e (ρ n z)) = (ψ n : ℂ) * k (e z)
    rw [hint, hk u, ← hχ, hu]
  · intro hf
    refine ⟨f.comp e.symm.toLinearMap, ?_, ?_⟩
    · intro u z
      have hint := LinearMap.congr_fun (e.symm.isIntertwining' (axis u : H)) z
      change e.symm (σ (β (axis u)) z) = ρ (axis u) (e.symm z) at hint
      rw [haxis] at hint
      change f (e.symm (σ u z)) = (χ u : ℂ) * f (e.symm z)
      rw [hint, hf (axis u), hχ]
    · apply LinearMap.ext
      intro z
      change f (e.symm (e z)) = f z
      rw [e.symm_apply_apply]

/-- Cycles preserve the Whittaker line, and the full Levi family inherits
the residual Whittaker spaces and the strong generic member property. -/
theorem leviGenericMember : LeviGenericMemberStatement.{g, v, y, h, m, b, j, x, u, r, s, t} := by
  constructor
  · rintro G _ N χ V _ _ π ω hω hspan n X _ _ ρ ⟨e⟩
    have hline : Module.finrank ℂ (functionals N χ π) = 1 := by
      refine finrank_eq_one_iff'.mpr ⟨ω, hω, fun ℓ => ?_⟩
      obtain ⟨c, hc⟩ := hspan ℓ
      exact ⟨c, hc.symm⟩
    let axis : Fin (n + 1) → N → cycleSubgroup N n := fun i z =>
      ⟨Pi.mulSingle i z.val, (mulSingle_mem_cycleSubgroup i z.val).mpr z.property⟩
    obtain ⟨E⟩ := residual_slice_equiv (0 : Fin (n + 1)) (MulEquiv.refl (Fin (n + 1) → G))
      (cycleSubgroup N n) (cycleCharacter N n χ) (fun _ => N) (fun _ => χ) axis
      (fun _ _ => rfl) (fun i z => cycleCharacter_mulSingle N n χ i z _)
      (fun u => mem_cycleSubgroup.mp u.property) ρ (fun _ => π) e (fun _ _ => hline)
    exact E.finrank_eq.trans hline
  · intro M _ ι _ _ r H _ α U χ N ψ axis haxis hχ hU J X _ _ π V _ _ ρ he hline
      R _ β U₀ χ₀ axis₀ haxis₀ hχ₀ hN W _ _ σ hd
    have equiv (a : J) : Nonempty (functionals U χ (π a) ≃ₗ[ℂ] functionals U₀ χ₀ (σ a)) := by
      obtain ⟨e⟩ := he a
      obtain ⟨d⟩ := hd a
      obtain ⟨E⟩ := residual_slice_equiv r α U χ N ψ (fun i => axis i) haxis hχ hU
        (π a) (ρ a) e (hline a)
      obtain ⟨D⟩ := change_residual_coordinates β (N r) (ψ r) U₀ χ₀ axis₀ haxis₀ hχ₀ hN
        (ρ a r) (σ a) d
      exact ⟨E.trans D⟩
    refine ⟨equiv, ?_⟩
    rintro S label ⟨a, ha, huniq, htriv⟩ T q
    have generic (b : J) : Nontrivial (functionals U χ (π b)) ↔
        Nontrivial (functionals U₀ χ₀ (σ b)) := by
      obtain ⟨E⟩ := equiv b
      exact E.toEquiv.nontrivial_congr
    exact ⟨a, (generic a).mpr ha, fun b hb => huniq b ((generic b).mp hb),
      fun z => htriv (q z)⟩

end Langlands.Endoscopy.Tempered
