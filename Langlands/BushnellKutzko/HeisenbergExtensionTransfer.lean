import Langlands.BushnellKutzko.CoinductionScalarEigenvector
import Langlands.BushnellKutzko.ScalarExtensionSplitOccurrence
import Langlands.BushnellKutzko.ExtensionFromInducedDegree
import Langlands.BushnellKutzko.BetaExtensionTwist.Intertwining

/-!
# Extending a scalar extension through an equivalence of coinduced representations
-/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation Langlands.Clifford

universe uG uW₁ uW₂

variable {G : Type uG} [Group G] {U Q J₁ H₁ J₂ H₂ B UB : Subgroup G}
  {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
  {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]

/-- **An extension determined by its coinduction, and its intertwining.** Let `J₁ ≤ Q ≤ U` and
`H₂ ≤ J₂ ≤ U` be subgroups with `Q`, `J₂` of finite index in `U` and `H₂` of finite index in
`J₂`, and let `H₁ ≤ J₁`. Let `η₁` be an irreducible representation of `J₁` on a
finite-dimensional space and `η₂` a representation of `J₂` on a nonzero finite-dimensional space.
Suppose that `ηᵢ` acts through scalars `θᵢ` on `Hᵢ` with trace zero off `Hᵢ`, that `J₁`
normalizes `H₁`, and that `θ₁` and `θ₂` agree on `H₁ ∩ H₂`. Suppose that the self-intertwining
of `η₁` lies in `J₁ B J₁` for a subgroup `B` with `B ∩ U ≤ UB ≤ Q`, that every element `y` of
`B` intertwines `η₂` and has `y⁻¹J₂y ∩ J₂` of finite index in `J₂`, and that
`U y U ∩ B ⊆ UB y UB` for `y ∈ B`. Suppose finally that a normal finite-index subgroup
`N ≤ H₁` of `J₁` acts trivially on `η₁` and on the representation of `U` coinduced from `η₂`,
and that the degrees match: `dim η₂ · (U : J₂) = (U : Q) · dim η₁`. Then `η₁` extends to a
representation `ηQ` of `Q` on its own space, the representations of `U` coinduced from `η₂` and
from `ηQ` are equivalent, and every element of `B` intertwines `ηQ` with itself. -/
theorem exists_extension_coind_equiv
    (hJ₁Q : J₁ ≤ Q) (hQU : Q ≤ U) (hH₁J₁ : H₁ ≤ J₁) (hH₂J₂ : H₂ ≤ J₂) (hJ₂U : J₂ ≤ U)
    (hUBQ : UB ≤ Q) (hBU : ∀ b ∈ B, b ∈ U → b ∈ UB)
    [(Q.subgroupOf U).FiniteIndex] [(J₂.subgroupOf U).FiniteIndex]
    [(H₂.subgroupOf J₂).FiniteIndex]
    (η₁ : Representation ℂ J₁ W₁) [η₁.IsIrreducible] (η₂ : Representation ℂ J₂ W₂) [Nontrivial W₂]
    (θ₁ : H₁ →* ℂˣ) (θ₂ : H₂ →* ℂˣ)
    (hscalar₁ : ∀ h : H₁, η₁ (Subgroup.inclusion hH₁J₁ h) = ((θ₁ h : ℂˣ) : ℂ) • LinearMap.id)
    (hscalar₂ : ∀ h : H₂, η₂ (Subgroup.inclusion hH₂J₂ h) = ((θ₂ h : ℂˣ) : ℂ) • LinearMap.id)
    (htrace₁ : ∀ g : J₁, (g : G) ∉ H₁ → η₁.character g = 0)
    (htrace₂ : ∀ g : J₂, (g : G) ∉ H₂ → η₂.character g = 0)
    (hnorm₁ : ∀ (j : J₁) (a : H₁), (j : G) * a * (j : G)⁻¹ ∈ H₁)
    (hagree : ∀ (a : H₂) (b : H₁), (a : G) = b → θ₂ a = θ₁ b)
    (hI₁ : ∀ x : G, Intertwines η₁ η₁ x → ∃ j ∈ J₁, ∃ b ∈ B, ∃ j' ∈ J₁, x = j * b * j')
    (hI₂ : ∀ b ∈ B, Intertwines η₂ η₂ b)
    (hdom₂ : ∀ y ∈ B, ((intertwiningDomain J₂ J₂ y).subgroupOf J₂).FiniteIndex)
    (hdc : ∀ y ∈ B, ∀ u ∈ U, ∀ v ∈ U, u * y * v ∈ B →
      ∃ u' ∈ UB, ∃ v' ∈ UB, u * y * v = u' * y * v')
    (N : Subgroup J₁) [N.Normal] [N.FiniteIndex] (hNH : N ≤ H₁.subgroupOf J₁)
    (hNη₁ : N ≤ η₁.ker)
    (hNΛ : ∀ n : J₁, n ∈ N → coindOfLe hJ₂U η₂ ⟨n, hQU (hJ₁Q n.2)⟩ = 1)
    (hdeg : Module.finrank ℂ W₂ * (J₂.subgroupOf U).index =
      (Q.subgroupOf U).index * Module.finrank ℂ W₁) :
    ∃ ηQ : Representation ℂ Q W₁, ηQ.comp (Subgroup.inclusion hJ₁Q) = η₁ ∧
      Nonempty ((coindOfLe hJ₂U η₂).Equiv (coindOfLe hQU ηQ)) ∧
      ∀ y ∈ B, Intertwines ηQ ηQ y := by
  classical
  have hJ₁U : J₁ ≤ U := hJ₁Q.trans hQU
  have hH₁U : H₁ ≤ U := hH₁J₁.trans hJ₁U
  set π := coindOfLe hJ₂U η₂ with hπ
  have : FiniteDimensional ℂ (coindV (J₂.subgroupOf U).subtype (subgroupOfRep hJ₂U η₂)) :=
    finiteDimensional_coindV _ _
  -- an eigenvector of `θ₁` in the coinduction of `η₂`
  obtain ⟨v, hv0, hv⟩ :=
    exists_eigenvector_coindOfLe_of_scalar hJ₂U η₂ hH₂J₂ hH₁U θ₂ hscalar₂ htrace₂ θ₁ hagree
  -- a split copy of `η₁`
  let μ := π.comp (Subgroup.inclusion hJ₁U)
  have hNμ : N ≤ μ.ker := fun n hn => hNΛ n hn
  obtain ⟨i, p, hpi⟩ := exists_split_of_eigenvector hH₁J₁ θ₁ η₁ μ N hNH hNμ hNη₁ hscalar₁
    htrace₁ hnorm₁ v hv0 (fun a => hv a)
  -- extraction of the extension
  let H := J₁.subgroupOf U
  let A := Q.subgroupOf U
  have hHA : H ≤ A := fun x hx => hJ₁Q hx
  let ρ := subgroupOfRep hJ₁U η₁
  let i' : ρ.IntertwiningMap (π.comp H.subtype) :=
    ⟨i.toLinearMap, fun h => i.isIntertwining' (Subgroup.subgroupOfEquivOfLe hJ₁U h)⟩
  let p' : Representation.IntertwiningMap (π.comp H.subtype) ρ :=
    ⟨p.toLinearMap, fun h => p.isIntertwining' (Subgroup.subgroupOfEquivOfLe hJ₁U h)⟩
  have hsupp : ∀ x : U, Intertwines ρ ρ x → x ∈ A := by
    intro x hx
    obtain ⟨j, hj, b, hb, j', hj', hxeq⟩ := hI₁ _ (intertwines_of_intertwines_subgroupOfRep hJ₁U hx)
    have hbeq : b = j⁻¹ * x * j'⁻¹ := by rw [hxeq]; group
    have hbU : b ∈ U := by
      rw [hbeq]
      exact U.mul_mem (U.mul_mem (U.inv_mem (hJ₁U hj)) x.2) (U.inv_mem (hJ₁U hj'))
    change (x : G) ∈ Q
    rw [hxeq]
    exact Q.mul_mem (Q.mul_mem (hJ₁Q hj) (hUBQ (hBU b hb hbU))) (hJ₁Q hj')
  have hdim : Module.finrank ℂ (coindV (J₂.subgroupOf U).subtype (subgroupOfRep hJ₂U η₂)) =
      A.index * Module.finrank ℂ W₁ := by
    rw [finrank_coindV, mul_comm, hdeg]
  obtain ⟨κ, hκ, ⟨E⟩, -⟩ := extensionFromInducedDegree U H A hHA W₁ _ ρ π i' p' hpi hsupp hdim
  let ηQ : Representation ℂ Q W₁ := κ.comp (Subgroup.subgroupOfEquivOfLe hQU).symm.toMonoidHom
  have hext : ηQ.comp (Subgroup.inclusion hJ₁Q) = η₁ := by
    apply MonoidHom.ext
    intro j
    have h1 := congrArg (fun φ : H →* Module.End ℂ W₁ => φ ⟨⟨j, hJ₁U j.2⟩, j.2⟩) hκ
    exact h1
  have hsub : subgroupOfRep hQU ηQ = κ := by
    apply MonoidHom.ext
    intro a
    simp [ηQ, subgroupOfRep]
  have hE : Nonempty ((coindOfLe hJ₂U η₂).Equiv (coindOfLe hQU ηQ)) := by
    unfold coindOfLe
    rw [hsub]
    exact ⟨E⟩
  obtain ⟨E'⟩ := hE
  refine ⟨ηQ, hext, ⟨E'⟩, fun y hy => ?_⟩
  -- the intertwining of `ηQ`
  have := hdom₂ y hy
  have h3 : Intertwines π π y := intertwines_coindOfLe_of_intertwines (hI₂ y hy)
  have h4 : Intertwines (coindOfLe hQU ηQ) (coindOfLe hQU ηQ) y := intertwines_of_equiv E' E' h3
  obtain ⟨a, ha, b, hb, h5⟩ := exists_intertwines_of_intertwines_coindOfLe h4
  have h6 : Intertwines (ηQ.comp (Subgroup.inclusion hJ₁Q)) (ηQ.comp (Subgroup.inclusion hJ₁Q))
      (a * y * b) := by
    obtain ⟨f, hf⟩ := h5
    refine ⟨intertwiningSpaceRestrict hJ₁Q ηQ _ f, fun h0 => hf ?_⟩
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    exact LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) w
  rw [hext] at h6
  obtain ⟨j, hj, c, hc, j', hj', hceq⟩ := hI₁ _ h6
  have hc' : (j⁻¹ * a) * y * (b * j'⁻¹) = c := by
    have : c = j⁻¹ * (a * y * b) * j'⁻¹ := by rw [hceq]; group
    rw [this]
    group
  obtain ⟨u', hu', v', hv', huv⟩ := hdc y hy (j⁻¹ * a) (U.mul_mem (U.inv_mem (hJ₁U hj)) ha)
    (b * j'⁻¹) (U.mul_mem hb (U.inv_mem (hJ₁U hj'))) (hc' ▸ hc)
  have hyeq : y = (u'⁻¹ * j⁻¹) * (a * y * b) * (j'⁻¹ * v'⁻¹) := by
    have h7 : a * y * b = j * (u' * y * v') * j' := by
      rw [← huv]
      group
    rw [h7]
    group
  have hl : u'⁻¹ * j⁻¹ ∈ Q := Q.mul_mem (Q.inv_mem (hUBQ hu')) (Q.inv_mem (hJ₁Q hj))
  have hr : j'⁻¹ * v'⁻¹ ∈ Q := Q.mul_mem (Q.inv_mem (hJ₁Q hj')) (Q.inv_mem (hUBQ hv'))
  rw [hyeq]
  exact (intertwines_mul_left_right_iff ηQ (a * y * b) ⟨_, hl⟩ ⟨_, hr⟩).mpr h5

end Langlands.BushnellKutzko
