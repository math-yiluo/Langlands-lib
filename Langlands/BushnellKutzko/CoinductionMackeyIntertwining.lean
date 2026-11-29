import Langlands.BushnellKutzko.CoinductionAtFiniteIndex
import Langlands.BushnellKutzko.FiniteIndexKernelSemisimplicity
import Langlands.BushnellKutzko.AmbientSubgroupIntertwining
import Langlands.Representation.CuspidalSupport.NormKernelSummandPullback
import Langlands.Representation.CuspidalSupport.InducedJacquetCount

/-! # Mackey formulas for intertwining of coinduced representations -/

noncomputable section

open Representation

namespace Langlands.BushnellKutzko

universe uG uΛ uX uY uW₁ uW₂

section Symmetry

variable {Λ : Type uΛ} [Group Λ] {X : Type uX} {Y : Type uY}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Between semisimple representations, a nonzero map in one direction gives a nonzero map in
the other: they share an irreducible constituent. -/
theorem exists_intertwiningMap_ne_zero_symm {α : Representation ℂ Λ X}
    {β : Representation ℂ Λ Y} (hα : α.IsSemisimpleRepresentation)
    (hβ : β.IsSemisimpleRepresentation) (f : α.IntertwiningMap β) (hf : f ≠ 0) :
    ∃ g : β.IntertwiningMap α, g ≠ 0 := by
  let := hα
  obtain ⟨C, hC⟩ := exists_isCompl f.ker
  have hC' : IsCompl f.ker.toSubmodule C.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hC.disjoint)),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule
        (codisjoint_iff.mp hC.codisjoint))⟩
  let i : C.toRepresentation.IntertwiningMap α := ⟨C.toSubmodule.subtype, fun _ => rfl⟩
  let J := f.comp i
  have hJ : Function.Injective J := by
    intro a b hab
    have hmem : (a : X) - b ∈ f.ker.toSubmodule ⊓ C.toSubmodule := by
      refine ⟨?_, C.toSubmodule.sub_mem a.2 b.2⟩
      change f ((a : X) - b) = 0
      rw [map_sub, sub_eq_zero]
      exact hab
    rw [hC'.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem
  have hT : i ≠ 0 := by
    intro hi
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ f.ker.toSubmodule ⊔ C.toSubmodule := by
      rw [hC'.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    have hc0 : c = 0 := by
      have := congrArg (fun m : C.toRepresentation.IntertwiningMap α => m ⟨c, hc⟩) hi
      exact this
    have ha' : f a = 0 := ha
    change f (a + c) = 0
    rw [map_add, ha', hc0, map_zero, add_zero]
  exact Langlands.CuspidalSupport.exists_intertwining_ne_zero_of_semisimple hβ J hJ i hT

end Symmetry

section Intertwining

variable {G : Type uG} [Group G]

variable {K₁ K₂ : Subgroup G} {W₁ : Type uW₁} {W₂ : Type uW₂}
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

/-- `x` intertwines `ρ₁` with `ρ₂` exactly when `x⁻¹` intertwines `ρ₂` with `ρ₁`, provided the
restrictions to the common domain are semisimple. -/
theorem intertwines_inv_of_semisimple (ρ₁ : Representation ℂ K₁ W₁)
    (ρ₂ : Representation ℂ K₂ W₂) {x : G}
    (h₁ : Representation.IsSemisimpleRepresentation (ρ₁.comp (intertwiningDomainConj K₁ K₂ x)))
    (h₂ : Representation.IsSemisimpleRepresentation (ρ₂.comp (intertwiningDomainIncl K₁ K₂ x)))
    (hx : Intertwines ρ₁ ρ₂ x) : Intertwines ρ₂ ρ₁ x⁻¹ := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := exists_intertwiningMap_ne_zero_symm h₁ h₂ f hf
  refine ⟨⟨g.toLinearMap, fun h => ?_⟩, fun h0 => hg ?_⟩
  · let d : intertwiningDomain K₁ K₂ x :=
      ⟨intertwiningDomainConj K₂ K₁ x⁻¹ h, by
        change x * (x⁻¹ * (h : G) * x⁻¹⁻¹) * x⁻¹ ∈ K₁
        rw [show x * (x⁻¹ * (h : G) * x⁻¹⁻¹) * x⁻¹ = h by group]
        exact h.2.2, (intertwiningDomainConj K₂ K₁ x⁻¹ h).2⟩
    have hc : intertwiningDomainConj K₁ K₂ x d = intertwiningDomainIncl K₂ K₁ x⁻¹ h := by
      apply Subtype.ext
      change x * (x⁻¹ * (h : G) * x⁻¹⁻¹) * x⁻¹ = h
      group
    have hi : intertwiningDomainIncl K₁ K₂ x d = intertwiningDomainConj K₂ K₁ x⁻¹ h :=
      Subtype.ext rfl
    have he := g.isIntertwining' d
    change g.toLinearMap ∘ₗ ρ₂ (intertwiningDomainIncl K₁ K₂ x d) =
      ρ₁ (intertwiningDomainConj K₁ K₂ x d) ∘ₗ g.toLinearMap at he
    rw [hc, hi] at he
    exact he
  · apply IntertwiningMap.ext
    exact congrArg (fun m : intertwiningSpace ρ₂ ρ₁ x⁻¹ => m.toLinearMap) h0

end Intertwining

section Coinduction

variable {G : Type uG} [Group G] {Γ M K : Subgroup G}
  {X : Type uX} {Y : Type uY} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

set_option maxHeartbeats 1000000 in
/-- **One-sided Mackey formula for algebraic coinduction.** Let `K ≤ Γ ≤ G` and let `ρ` be a
finite-dimensional representation of `K`. An element `x ∈ G` intertwines a finite-dimensional
representation `τ` of `M ≤ G` with the coinduction of `ρ` to `Γ` exactly when some `x γ`,
`γ ∈ Γ`, intertwines `τ` with `ρ`. -/
theorem intertwines_coind_iff (hKΓ : K ≤ Γ) (τ : Representation ℂ M X)
    (ρ : Representation ℂ K Y) (x : G) :
    Intertwines τ (coind (K.subgroupOf Γ).subtype (toAmbient hKΓ ρ)) x ↔
      ∃ γ ∈ Γ, Intertwines τ ρ (x * γ) := by
  classical
  let π := coind (K.subgroupOf Γ).subtype (toAmbient hKΓ ρ)
  let D := intertwiningDomain M Γ x
  have hDΓ : D ≤ Γ := inf_le_right
  let D' : Subgroup Γ := D.subgroupOf Γ
  let eD : D' ≃* D := Subgroup.subgroupOfEquivOfLe hDΓ
  let τ' : Representation ℂ D' X := (τ.comp (intertwiningDomainConj M Γ x)).comp eD.toMonoidHom
  have hA : Intertwines τ π x ↔ ∃ F : τ'.IntertwiningMap (π.comp D'.subtype), F ≠ 0 := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨f.toLinearMap, fun d => f.isIntertwining' (eD d)⟩, fun h0 => hf ?_⟩
      apply IntertwiningMap.ext
      exact congrArg (fun m : τ'.IntertwiningMap (π.comp D'.subtype) => m.toLinearMap) h0
    · rintro ⟨F, hF⟩
      refine ⟨⟨F.toLinearMap, fun d => F.isIntertwining' (eD.symm d)⟩, fun h0 => hF ?_⟩
      apply IntertwiningMap.ext
      exact congrArg (fun m : intertwiningSpace τ π x => m.toLinearMap) h0
  have hconj (γ : Γ) (h : intertwiningDomain D' (K.subgroupOf Γ) γ) :
      intertwiningDomainConj M Γ x (eD (intertwiningDomainConj D' (K.subgroupOf Γ) γ h)) =
        ⟨x * γ * ((h : Γ) : G) * (x * γ)⁻¹, by
          have h1 := (intertwiningDomainConj M Γ x
            (eD (intertwiningDomainConj D' (K.subgroupOf Γ) γ h))).2
          change x * ((γ : G) * ((h : Γ) : G) * (γ : G)⁻¹) * x⁻¹ ∈ M at h1
          rw [show x * γ * ((h : Γ) : G) * (x * γ)⁻¹ =
            x * ((γ : G) * ((h : Γ) : G) * (γ : G)⁻¹) * x⁻¹ by group]
          exact h1⟩ := by
    apply Subtype.ext
    change x * ((γ : G) * ((h : Γ) : G) * (γ : G)⁻¹) * x⁻¹ = x * γ * ((h : Γ) : G) * (x * γ)⁻¹
    group
  have hC : ∀ γ : Γ, Intertwines τ' (toAmbient hKΓ ρ) γ ↔ Intertwines τ ρ (x * γ) := by
    intro γ
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨f.toLinearMap, fun h => ?_⟩, fun h0 => hf ?_⟩
      · have hmem : (γ : G) * h * (γ : G)⁻¹ ∈ D := by
          refine ⟨?_, show _ ∈ Γ from Γ.mul_mem (Γ.mul_mem γ.2 (hKΓ h.2.2)) (Γ.inv_mem γ.2)⟩
          change x * ((γ : G) * h * (γ : G)⁻¹) * x⁻¹ ∈ M
          have h1 := h.2.1
          change x * γ * (h : G) * (x * γ)⁻¹ ∈ M at h1
          rw [show x * ((γ : G) * h * (γ : G)⁻¹) * x⁻¹ = x * γ * (h : G) * (x * γ)⁻¹ by group]
          exact h1
        let h' : intertwiningDomain D' (K.subgroupOf Γ) γ := ⟨⟨h, hKΓ h.2.2⟩, hmem, h.2.2⟩
        have he := f.isIntertwining' h'
        change f.toLinearMap ∘ₗ τ (intertwiningDomainConj M Γ x
            (eD (intertwiningDomainConj D' (K.subgroupOf Γ) γ h'))) =
          ρ (intertwiningDomainIncl M K (x * γ) h) ∘ₗ f.toLinearMap at he
        rw [hconj γ h'] at he
        exact he
      · apply IntertwiningMap.ext
        exact congrArg (fun m : intertwiningSpace τ ρ (x * γ) => m.toLinearMap) h0
    · rintro ⟨f, hf⟩
      refine ⟨⟨f.toLinearMap, fun h' => ?_⟩, fun h0 => hf ?_⟩
      · have hmem : x * γ * ((h' : Γ) : G) * (x * γ)⁻¹ ∈ M := by
          have h1 := h'.2.1.1
          change x * ((γ : G) * ((h' : Γ) : G) * (γ : G)⁻¹) * x⁻¹ ∈ M at h1
          rw [show x * γ * ((h' : Γ) : G) * (x * γ)⁻¹ =
            x * ((γ : G) * ((h' : Γ) : G) * (γ : G)⁻¹) * x⁻¹ by group]
          exact h1
        let h : intertwiningDomain M K (x * γ) := ⟨(h' : Γ), hmem, h'.2.2⟩
        have he := f.isIntertwining' h
        change f.toLinearMap ∘ₗ τ (intertwiningDomainConj M K (x * γ) h) =
          ρ (intertwiningDomainIncl M K (x * γ) h) ∘ₗ f.toLinearMap at he
        change f.toLinearMap ∘ₗ τ (intertwiningDomainConj M Γ x
            (eD (intertwiningDomainConj D' (K.subgroupOf Γ) γ h'))) =
          ρ (intertwiningDomainIncl M K (x * γ) h) ∘ₗ f.toLinearMap
        rw [hconj γ h']
        exact he
      · apply IntertwiningMap.ext
        exact congrArg (fun m : intertwiningSpace τ' (toAmbient hKΓ ρ) γ => m.toLinearMap) h0
  rw [hA]
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨γ, hγ⟩ := exists_intertwines_of_intertwiner_to_coind τ' (toAmbient hKΓ ρ) F hF
    exact ⟨γ, γ.2, (hC γ).mp hγ⟩
  · rintro ⟨γ, hγΓ, hγ⟩
    exact exists_intertwiner_to_coind_of_intertwines τ' (toAmbient hKΓ ρ)
      ((hC ⟨γ, hγΓ⟩).mpr hγ)

end Coinduction

section Invariance

variable {G : Type uG} [Group G] {K₁ K₂ : Subgroup G} {W₁ : Type uW₁} {W₂ : Type uW₂}
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

/-- Intertwining is unchanged by multiplying by elements of the two groups. -/
theorem Intertwines.mul_mul {ρ₁ : Representation ℂ K₁ W₁} {ρ₂ : Representation ℂ K₂ W₂} {x : G}
    (hx : Intertwines ρ₁ ρ₂ x) (k₁ : K₁) (k₂ : K₂) :
    Intertwines ρ₁ ρ₂ ((k₁ : G) * x * k₂) := by
  obtain ⟨f, hf⟩ := hx
  let y := (k₁ : G) * x * k₂
  refine ⟨⟨ρ₂ k₂⁻¹ ∘ₗ f.toLinearMap ∘ₗ ρ₁ k₁⁻¹, fun h => ?_⟩, fun h0 => hf ?_⟩
  · let h' : intertwiningDomain K₁ K₂ x := ⟨(k₂ : G) * h * (k₂ : G)⁻¹, by
      have h1 := h.2.1
      change y * (h : G) * y⁻¹ ∈ K₁ at h1
      change x * ((k₂ : G) * h * (k₂ : G)⁻¹) * x⁻¹ ∈ K₁
      rw [show x * ((k₂ : G) * h * (k₂ : G)⁻¹) * x⁻¹ = (k₁ : G)⁻¹ * (y * h * y⁻¹) * k₁ by
        simp only [y]; group]
      exact K₁.mul_mem (K₁.mul_mem (K₁.inv_mem k₁.2) h1) k₁.2,
      K₂.mul_mem (K₂.mul_mem k₂.2 h.2.2) (K₂.inv_mem k₂.2)⟩
    have hc : k₁⁻¹ * intertwiningDomainConj K₁ K₂ y h =
        intertwiningDomainConj K₁ K₂ x h' * k₁⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_intertwiningDomainConj, h', y]
      group
    have hi : k₂⁻¹ * intertwiningDomainIncl K₁ K₂ x h' = intertwiningDomainIncl K₁ K₂ y h * k₂⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_intertwiningDomainIncl, h']
      group
    have he : ∀ w, f (ρ₁ (intertwiningDomainConj K₁ K₂ x h') w) =
        ρ₂ (intertwiningDomainIncl K₁ K₂ x h') (f w) := fun w =>
      Representation.IntertwiningMap.isIntertwining _ _ f h' w
    apply LinearMap.ext
    intro v
    change ρ₂ k₂⁻¹ (f (ρ₁ k₁⁻¹ (ρ₁ (intertwiningDomainConj K₁ K₂ y h) v))) =
      ρ₂ (intertwiningDomainIncl K₁ K₂ y h) (ρ₂ k₂⁻¹ (f (ρ₁ k₁⁻¹ v)))
    rw [← Module.End.mul_apply (ρ₁ k₁⁻¹), ← map_mul, hc, map_mul, Module.End.mul_apply]
    change ρ₂ k₂⁻¹ (f (ρ₁ (intertwiningDomainConj K₁ K₂ x h') (ρ₁ k₁⁻¹ v))) = _
    rw [he]
    rw [← Module.End.mul_apply (ρ₂ k₂⁻¹), ← map_mul, hi, map_mul, Module.End.mul_apply]
  · apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun m : intertwiningSpace ρ₁ ρ₂ y => m (ρ₁ k₁ v)) h0
    change ρ₂ k₂⁻¹ (f (ρ₁ k₁⁻¹ (ρ₁ k₁ v))) = 0 at hv
    rw [← Module.End.mul_apply (ρ₁ k₁⁻¹), ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at hv
    have := congrArg (ρ₂ k₂) hv
    rw [← Module.End.mul_apply (ρ₂ k₂), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_zero] at this
    exact this

/-- Intertwining passes to restrictions to subgroups: the same map intertwines on the smaller
domain. -/
theorem Intertwines.restrict {ρ₁ : Representation ℂ K₁ W₁} {ρ₂ : Representation ℂ K₂ W₂} {x : G}
    (hx : Intertwines ρ₁ ρ₂ x) {L₁ L₂ : Subgroup G} (h₁ : L₁ ≤ K₁) (h₂ : L₂ ≤ K₂) :
    Intertwines (ρ₁.comp (Subgroup.inclusion h₁)) (ρ₂.comp (Subgroup.inclusion h₂)) x := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨⟨f.toLinearMap, fun h => ?_⟩, fun h0 => hf ?_⟩
  · let h' : intertwiningDomain K₁ K₂ x := ⟨h, h₁ h.2.1, h₂ h.2.2⟩
    exact f.isIntertwining' h'
  · apply IntertwiningMap.ext
    exact congrArg (fun m : intertwiningSpace (ρ₁.comp (Subgroup.inclusion h₁))
      (ρ₂.comp (Subgroup.inclusion h₂)) x => m.toLinearMap) h0

/-- Intertwining by `k₁ x k₂` is equivalent to intertwining by `x`. -/
theorem intertwines_mul_mul_iff {ρ₁ : Representation ℂ K₁ W₁} {ρ₂ : Representation ℂ K₂ W₂}
    (x : G) (k₁ : K₁) (k₂ : K₂) :
    Intertwines ρ₁ ρ₂ ((k₁ : G) * x * k₂) ↔ Intertwines ρ₁ ρ₂ x := by
  refine ⟨fun h => ?_, fun h => h.mul_mul k₁ k₂⟩
  have := h.mul_mul k₁⁻¹ k₂⁻¹
  simpa only [Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using this

variable {V₁ : Type*} {V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]

/-- Intertwining depends only on the equivalence classes of the two representations. -/
theorem Intertwines.of_equiv {ρ₁ : Representation ℂ K₁ W₁} {ρ₂ : Representation ℂ K₂ W₂}
    {σ₁ : Representation ℂ K₁ V₁} {σ₂ : Representation ℂ K₂ V₂} {x : G}
    (hx : Intertwines ρ₁ ρ₂ x) (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) : Intertwines σ₁ σ₂ x := by
  obtain ⟨f, hf⟩ := hx
  let a := compRepresentationEquiv e₁ (intertwiningDomainConj K₁ K₂ x)
  let b := compRepresentationEquiv e₂ (intertwiningDomainIncl K₁ K₂ x)
  refine ⟨b.toIntertwiningMap.comp (f.comp a.symm.toIntertwiningMap), fun h => hf ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change f v = 0
  apply b.injective
  change b (f v) = b 0
  have hz := congrArg (fun m => m (a v)) h
  change b (f (a.symm (a v))) = 0 at hz
  rw [a.symm_apply_apply] at hz
  rw [map_zero, hz]

/-- For a representation of `G` on a nonzero carrier, every element of `G` intertwines its two
subgroup restrictions through the action of its inverse. -/
theorem intertwines_comp_subtype {P Q : Subgroup G} (ρ : Representation ℂ G W₁) [Nontrivial W₁]
    (x : G) : Intertwines (ρ.comp P.subtype) (ρ.comp Q.subtype) x := by
  refine ⟨⟨ρ x⁻¹, fun h => ?_⟩, fun h0 => ?_⟩
  · apply LinearMap.ext
    intro v
    change ρ x⁻¹ (ρ (x * (h : G) * x⁻¹) v) = ρ h (ρ x⁻¹ v)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  · obtain ⟨v, hv⟩ := exists_ne (0 : W₁)
    apply hv
    have h1 := congrArg (fun m : intertwiningSpace (ρ.comp P.subtype) (ρ.comp Q.subtype) x =>
      ρ x (m.toLinearMap v)) h0
    change ρ x (ρ x⁻¹ v) = ρ x 0 at h1
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_zero] at h1
    exact h1

/-- Let `N` be normal in `G`. An element of `G` intertwining an irreducible representation of
`N` with itself conjugates it to an equivalent representation. -/
theorem equiv_conjNormal_of_intertwines {N : Subgroup G} [N.Normal] (η : Representation ℂ N W₁)
    [η.IsIrreducible] (g : G) (hg : Intertwines η η g) :
    Nonempty (η.Equiv (η.comp (MulAut.conjNormal g).toMonoidHom)) := by
  obtain ⟨f, hf⟩ := hg
  let f' : Representation.IntertwiningMap (η.comp (MulAut.conjNormal g).toMonoidHom) η :=
    ⟨f.toLinearMap, fun n => f.isIntertwining'
      ⟨n, Subgroup.Normal.conj_mem inferInstance _ n.2 g, n.2⟩⟩
  have hf' : f' ≠ 0 := by
    intro h0
    apply hf
    apply IntertwiningMap.ext
    exact congrArg (fun m : Representation.IntertwiningMap (η.comp (MulAut.conjNormal g).toMonoidHom) η =>
      m.toLinearMap) h0
  have : Representation.IsIrreducible (η.comp (MulAut.conjNormal g).toMonoidHom) :=
    Langlands.CuspidalSupport.JacquetLength.isIrreducible_comp _
      (MulAut.conjNormal g).surjective inferInstance
  exact ⟨(f'.ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero f').resolve_right hf')).symm⟩

end Invariance

section FiniteIndexTriviality

variable {Λ : Type uΛ} [Group Λ] {X : Type uX} [AddCommGroup X] [Module ℂ X]

/-- A representation is trivial on some subgroup of finite index. This holds for a
representation with open kernel on a compact group, including finite-dimensional smooth
representations of compact open subgroups of `GL_N(F)`. -/
def TrivialOnFiniteIndex (ρ : Representation ℂ Λ X) : Prop :=
  ∃ N : Subgroup Λ, N.FiniteIndex ∧ ∀ n ∈ N, ρ n = 1

theorem TrivialOnFiniteIndex.isSemisimpleRepresentation {ρ : Representation ℂ Λ X}
    (h : TrivialOnFiniteIndex ρ) : ρ.IsSemisimpleRepresentation := by
  obtain ⟨N, hN, h1⟩ := h
  exact isSemisimpleRepresentation_of_trivial_on_finiteIndex ρ N h1

theorem TrivialOnFiniteIndex.comp {Λ' : Type*} [Group Λ'] {ρ : Representation ℂ Λ X}
    (h : TrivialOnFiniteIndex ρ) (φ : Λ' →* Λ) : TrivialOnFiniteIndex (ρ.comp φ) := by
  obtain ⟨N, hN, h1⟩ := h
  exact ⟨N.comap φ, inferInstance, fun n hn => h1 _ hn⟩

/-- Coinduction from a subgroup of finite index preserves triviality on a subgroup of finite
index. -/
theorem TrivialOnFiniteIndex.coind {P : Subgroup Λ} [P.FiniteIndex]
    {ρ : Representation ℂ P X} (h : TrivialOnFiniteIndex ρ) :
    TrivialOnFiniteIndex (coind P.subtype ρ) := by
  obtain ⟨N, hN, h1⟩ := h
  let N' : Subgroup Λ := N.map P.subtype
  have hN' : N'.FiniteIndex := by
    constructor
    have hrel : N'.relIndex P ≠ 0 := by
      rw [Subgroup.relIndex, show N'.subgroupOf P = N from
        Subgroup.comap_map_eq_self_of_injective P.subtype_injective N]
      exact hN.index_ne_zero
    have := Subgroup.relIndex_mul_index (show N' ≤ P from Subgroup.map_subtype_le N)
    intro h0
    rw [h0] at this
    exact mul_ne_zero hrel (Subgroup.FiniteIndex.index_ne_zero (H := P)) this
  refine ⟨N'.normalCore, inferInstanceAs N'.normalCore.FiniteIndex, fun n hn => ?_⟩
  let : N'.normalCore.Normal := inferInstanceAs N'.normalCore.Normal
  refine coind_eq_one_of_normal ρ (fun x hx => ?_) hn
  obtain ⟨y, hy, hyx⟩ := Subgroup.normalCore_le N' hx
  refine ⟨hyx ▸ y.2, ?_⟩
  have : (⟨x, hyx ▸ y.2⟩ : P) = y := Subtype.ext hyx.symm
  rw [this]
  exact h1 y hy

end FiniteIndexTriviality

section TwoSided

variable {G : Type uG} [Group G] {Γ₁ Γ₂ K₁ K₂ : Subgroup G}
  {X : Type uX} {Y : Type uY} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

/-- **Two-sided Mackey formula.** Let `Kᵢ ≤ Γᵢ` with finite index and let `ρᵢ` be
finite-dimensional representations of `Kᵢ` trivial on subgroups of finite index. An element
`x ∈ G` intertwines the coinductions of `ρ₁` and `ρ₂` to `Γ₁` and `Γ₂` exactly when some
`γ₁ x γ₂`, `γᵢ ∈ Γᵢ`, intertwines `ρ₁` with `ρ₂`.

In the compact-open self-intertwining case, BK93 (4.1.1) identifies the Library
space at `x` for the induced representation with Hecke functions on `Γ x⁻¹ Γ`
in the algebra indexed by its contragredient. The same identification at `y` for
the inducing representation uses `K y⁻¹ K`. Transposing and inverting in both
algebras, as on printed p. 143, gives the support subspaces on `Γ x Γ` and `K y K`
in the algebras of the respective representations. The support comparison (4.1.5),
printed p. 146, then gives the nonvanishing criterion. -/
theorem intertwines_coind_coind_iff (hK₁ : K₁ ≤ Γ₁) (hK₂ : K₂ ≤ Γ₂)
    [(K₁.subgroupOf Γ₁).FiniteIndex] [(K₂.subgroupOf Γ₂).FiniteIndex]
    (ρ₁ : Representation ℂ K₁ X) (ρ₂ : Representation ℂ K₂ Y)
    (h₁ : TrivialOnFiniteIndex ρ₁) (h₂ : TrivialOnFiniteIndex ρ₂) (x : G) :
    Intertwines (coind (K₁.subgroupOf Γ₁).subtype (toAmbient hK₁ ρ₁))
        (coind (K₂.subgroupOf Γ₂).subtype (toAmbient hK₂ ρ₂)) x ↔
      ∃ γ₁ ∈ Γ₁, ∃ γ₂ ∈ Γ₂, Intertwines ρ₁ ρ₂ (γ₁ * x * γ₂) := by
  let π₁ := coind (K₁.subgroupOf Γ₁).subtype (toAmbient hK₁ ρ₁)
  let : FiniteDimensional ℂ (coindV (K₁.subgroupOf Γ₁).subtype (toAmbient hK₁ ρ₁)) :=
    finiteDimensional_coind_of_finiteIndex (toAmbient hK₁ ρ₁)
  have hπ₁ : TrivialOnFiniteIndex π₁ := (h₁.comp _).coind
  rw [intertwines_coind_iff hK₂ π₁ ρ₂ x]
  have step (γ₂ : G) : Intertwines π₁ ρ₂ (x * γ₂) ↔
      ∃ γ₁ ∈ Γ₁, Intertwines ρ₁ ρ₂ (γ₁⁻¹ * x * γ₂) := by
    constructor
    · intro h
      have h' := intertwines_inv_of_semisimple π₁ ρ₂ ((hπ₁.comp _).isSemisimpleRepresentation)
        ((h₂.comp _).isSemisimpleRepresentation) h
      rw [intertwines_coind_iff hK₁ ρ₂ ρ₁] at h'
      obtain ⟨γ₁, hγ₁, h''⟩ := h'
      have h3 := intertwines_inv_of_semisimple ρ₂ ρ₁ ((h₂.comp _).isSemisimpleRepresentation)
        ((h₁.comp _).isSemisimpleRepresentation) h''
      refine ⟨γ₁, hγ₁, ?_⟩
      convert h3 using 1
      group
    · rintro ⟨γ₁, hγ₁, h⟩
      have h3 := intertwines_inv_of_semisimple ρ₁ ρ₂ ((h₁.comp _).isSemisimpleRepresentation)
        ((h₂.comp _).isSemisimpleRepresentation) h
      have h4 : Intertwines ρ₂ (coind (K₁.subgroupOf Γ₁).subtype (toAmbient hK₁ ρ₁))
          (x * γ₂)⁻¹ := by
        rw [intertwines_coind_iff hK₁ ρ₂ ρ₁]
        refine ⟨γ₁, hγ₁, ?_⟩
        convert h3 using 1
        group
      have h5 := intertwines_inv_of_semisimple ρ₂ π₁ ((h₂.comp _).isSemisimpleRepresentation)
        ((hπ₁.comp _).isSemisimpleRepresentation) h4
      simpa only [inv_inv] using h5
  constructor
  · rintro ⟨γ₂, hγ₂, h⟩
    obtain ⟨γ₁, hγ₁, h'⟩ := (step γ₂).mp h
    exact ⟨γ₁⁻¹, Γ₁.inv_mem hγ₁, γ₂, hγ₂, h'⟩
  · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, h⟩
    refine ⟨γ₂, hγ₂, (step γ₂).mpr ⟨γ₁⁻¹, Γ₁.inv_mem hγ₁, ?_⟩⟩
    simpa only [inv_inv] using h

end TwoSided

end Langlands.BushnellKutzko
