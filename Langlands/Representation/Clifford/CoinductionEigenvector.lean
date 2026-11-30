import Langlands.Representation.Clifford.Coinduction

/-!
# Eigenvectors from an equivalence of coinduced representations
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uV uW uX

section Transfer

variable {K : Type uG} [Group K] (D : Subgroup K) [D.FiniteIndex]
variable {X : Type uX} [AddCommGroup X] [Module ℂ X]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

omit [Module ℂ X] in
/-- A sum over the left cosets of a finite-index subgroup of a right-invariant function is
invariant under left translation of the representatives. -/
theorem sum_out_mul_left (g : K → X) (hg : ∀ k : K, ∀ d : D, g (k * d) = g k) (k₀ : K) :
    ∑ c : K ⧸ D, g (k₀ * c.out) = ∑ c : K ⧸ D, g c.out := by
  have key : ∀ c : K ⧸ D, g (k₀ * c.out) = g ((k₀ • c).out) := by
    intro c
    have h : ((k₀ * c.out : K) : K ⧸ D) = ((k₀ • c).out : K ⧸ D) := by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have h3 : (k₀ * c.out)⁻¹ * (k₀ • c).out ∈ D := QuotientGroup.eq.mp h
    have hd : (k₀ • c).out = k₀ * c.out * ((⟨_, h3⟩ : D) : K) := by simp [mul_assoc]
    rw [hd, hg]
  simp_rw [key]
  exact Fintype.sum_equiv (MulAction.toPerm k₀) _ _ (fun c => rfl)

end Transfer

section Eigenvector

variable {Γ : Type uG} [Group Γ] (P J K : Subgroup Γ)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]
variable {X : Type uX} [AddCommGroup X] [Module ℂ X]
variable (κP : Representation ℂ P V) (κJ : Representation ℂ J W) (ρ : Representation ℂ Γ X)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The transfer to `K` of a linear map `φ : V → X`: the sum over the left cosets `c` of
`P ∩ K` in `K` of `ρ (c.out) (φ (f (c.out)⁻¹))`. -/
def coindTransfer [(P.subgroupOf K).FiniteIndex] (φ : V →ₗ[ℂ] X) :
    coindV P.subtype κP →ₗ[ℂ] X :=
  ∑ c : K ⧸ P.subgroupOf K,
    (ρ ((c.out : K) : Γ)).comp (φ.comp
      ((LinearMap.proj (((c.out : K) : Γ)⁻¹)).comp (coindV P.subtype κP).subtype))

variable {P K κP ρ}

theorem coindTransfer_apply [(P.subgroupOf K).FiniteIndex] (φ : V →ₗ[ℂ] X)
    (f : coindV P.subtype κP) :
    coindTransfer P K κP ρ φ f =
      ∑ c : K ⧸ P.subgroupOf K, ρ ((c.out : K) : Γ) (φ (f.1 ((c.out : K) : Γ)⁻¹)) := by
  simp [coindTransfer]

/-- The transfer of a map intertwining on `P ∩ K` is `K`-equivariant. -/
theorem coindTransfer_coind [(P.subgroupOf K).FiniteIndex] (φ : V →ₗ[ℂ] X)
    (hφ : ∀ x : P, (x : Γ) ∈ K → ∀ u, φ (κP x u) = ρ x (φ u)) (k : K)
    (f : coindV P.subtype κP) :
    coindTransfer P K κP ρ φ (κP.coind P.subtype (k : Γ) f) =
      ρ (k : Γ) (coindTransfer P K κP ρ φ f) := by
  rw [coindTransfer_apply, coindTransfer_apply]
  let g : K → X := fun y => ρ (y : Γ) (φ (f.1 (y : Γ)⁻¹))
  have hginv : ∀ y : K, ∀ d : P.subgroupOf K, g (y * d) = g y := by
    intro y d
    have hd : ((d : K) : Γ) ∈ P := d.2
    have hfd : f.1 (((d : K) : Γ)⁻¹ * (y : Γ)⁻¹) =
        κP ⟨((d : K) : Γ)⁻¹, P.inv_mem hd⟩ (f.1 (y : Γ)⁻¹) := f.2 ⟨_, P.inv_mem hd⟩ _
    simp only [g, Subgroup.coe_mul, mul_inv_rev, hfd]
    rw [hφ _ (K.inv_mem (d : K).2), map_mul, Module.End.mul_apply, ← Module.End.mul_apply (ρ _),
      ← map_mul]
    simp
  have h := sum_out_mul_left (P.subgroupOf K) g hginv k⁻¹
  change _ = ρ (k : Γ) (∑ c : K ⧸ P.subgroupOf K, g c.out)
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change ρ _ (φ (f.1 (((c.out : K) : Γ)⁻¹ * (k : Γ)))) =
    ρ (k : Γ) (ρ ((k⁻¹ * c.out : K) : Γ) (φ (f.1 ((k⁻¹ * c.out : K) : Γ)⁻¹)))
  rw [← Module.End.mul_apply, ← map_mul]
  simp

/-- The transfer of a map intertwining on `P ∩ K` extends that map along extension by zero. -/
theorem coindTransfer_extendByZero [(P.subgroupOf K).FiniteIndex] (φ : V →ₗ[ℂ] X)
    (hφ : ∀ x : P, (x : Γ) ∈ K → ∀ u, φ (κP x u) = ρ x (φ u)) (u : V) :
    coindTransfer P K κP ρ φ (extendByZero P κP u) = φ u := by
  rw [coindTransfer_apply, Finset.sum_eq_single ((1 : K) : K ⧸ P.subgroupOf K)]
  · have hmem : ((((1 : K) : K ⧸ P.subgroupOf K).out : K) : Γ) ∈ P := by
      have := QuotientGroup.eq.mp (QuotientGroup.out_eq' ((1 : K) : K ⧸ P.subgroupOf K))
      simpa using P.inv_mem this
    rw [extendByZero_apply_of_mem _ (P.inv_mem hmem)]
    have hK := (((1 : K) : K ⧸ P.subgroupOf K).out : K).2
    rw [hφ _ (K.inv_mem hK), ← Module.End.mul_apply, ← map_mul]
    simp
  · intro c _ hc
    rw [extendByZero_apply_of_not_mem, map_zero, map_zero]
    intro hmem
    apply hc
    rw [← QuotientGroup.out_eq' c]
    apply QuotientGroup.eq.mpr
    change (((c.out : K)⁻¹ * 1 : K) : Γ) ∈ P
    simpa using hmem
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (P K κP ρ)

/-- **Eigenvectors from an equivalence of coinduced representations.** Let `P`, `J`, `K` be
subgroups of `Γ`, with `P ∩ K` of finite index in `K`, `J` of finite index in `Γ` and
`Γ = K J`. Let `κP`, `κJ` be representations of `P`, `J` whose coinductions to `Γ` are
equivalent, `ρ` a representation of `Γ`, and `φ` a nonzero linear map from the space of `κP`
to that of `ρ` intertwining on `P ∩ K`. If `κJ` acts on a subgroup `H ≤ J ∩ K` through scalars
`χ`, then `ρ` has a nonzero vector on which `H` acts through `χ`. -/
theorem exists_eigenvector_of_coind_equiv [(P.subgroupOf K).FiniteIndex] [J.FiniteIndex]
    (E : (κP.coind P.subtype).Equiv (κJ.coind J.subtype))
    (hΓ : ∀ γ : Γ, ∃ k ∈ K, ∃ j ∈ J, γ = k * j)
    (H : Subgroup Γ) (hHJ : H ≤ J) (hHK : H ≤ K) (χ : H → ℂ)
    (hχ : ∀ h : H, κJ ⟨h, hHJ h.2⟩ = χ h • (1 : Module.End ℂ W))
    (φ : V →ₗ[ℂ] X) (hφ0 : φ ≠ 0)
    (hφ : ∀ x : P, (x : Γ) ∈ K → ∀ u, φ (κP x u) = ρ x (φ u)) :
    ∃ v : X, v ≠ 0 ∧ ∀ h : H, ρ h v = χ h • v := by
  classical
  let Ψ : coindV J.subtype κJ →ₗ[ℂ] X :=
    coindTransfer P K κP ρ φ ∘ₗ E.symm.toIntertwiningMap.toLinearMap
  have hΨK : ∀ k : K, ∀ f : coindV J.subtype κJ,
      Ψ (κJ.coind J.subtype (k : Γ) f) = ρ (k : Γ) (Ψ f) := by
    intro k f
    change coindTransfer P K κP ρ φ (E.symm.toIntertwiningMap (κJ.coind J.subtype (k : Γ) f)) =
      ρ (k : Γ) (coindTransfer P K κP ρ φ (E.symm.toIntertwiningMap f))
    rw [IntertwiningMap.isIntertwining, coindTransfer_coind φ hφ]
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra hcon
    exact hφ0 (LinearMap.ext fun u => by_contra fun h => hcon ⟨u, h⟩)
  obtain ⟨f₀, hf₀⟩ : ∃ f : coindV J.subtype κJ, Ψ f ≠ 0 := by
    refine ⟨E (extendByZero P κP u), ?_⟩
    change coindTransfer P K κP ρ φ (E.symm (E (extendByZero P κP u))) ≠ 0
    rw [Representation.Equiv.symm_apply_apply, coindTransfer_extendByZero φ hφ]
    exact hu
  rw [← sum_coind_extendByZero f₀, map_sum] at hf₀
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf₀
  obtain ⟨k, hk, j, hj, hkj⟩ := hΓ (q.out)⁻¹
  rw [hkj, map_mul, Module.End.mul_apply, coind_extendByZero ⟨j, hj⟩,
    hΨK ⟨k, hk⟩] at hq
  set w := κJ ⟨j, hj⟩ (f₀.1 q.out)
  refine ⟨Ψ (extendByZero J κJ w), fun h => hq (by rw [h, map_zero]), fun h => ?_⟩
  have h1 := hΨK ⟨h, hHK h.2⟩ (extendByZero J κJ w)
  have h2 := coind_extendByZero (θ := κJ) ⟨h, hHJ h.2⟩ w
  change Ψ (κJ.coind J.subtype (h : Γ) (extendByZero J κJ w)) = _ at h1
  rw [← h1, h2, hχ, LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smul]

end Eigenvector

end Langlands.Clifford
