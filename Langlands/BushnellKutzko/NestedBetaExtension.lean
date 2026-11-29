import Langlands.BushnellKutzko.NestedInductionIndices
import Langlands.BushnellKutzko.CentralizerStableExtensions
import Langlands.BushnellKutzko.HeisenbergExtensionIntertwining
import Langlands.BushnellKutzko.InducedRepresentationComparison

/-! # Transporting an extension along nested orders (BK93 (5.2.5)) -/

noncomputable section

open ValuativeRel Representation
open scoped Pointwise MonoidAlgebra

namespace Langlands.BushnellKutzko

universe uF uV uW uW₁ uW₂ uX uY

section Generic

variable {G : Type*} [Group G] {X : Type uX} {Y : Type uY}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- An intertwiner into a restriction is an intertwiner into the whole representation when the
intertwining domain already lies in the smaller group. -/
theorem Intertwines.of_comp_inclusion_right {K₁ K₂ K₂' : Subgroup G}
    {ρ₁ : Representation ℂ K₁ X} {ρ₂ : Representation ℂ K₂ Y} {x : G} (h : K₂' ≤ K₂)
    (hx : Intertwines ρ₁ (ρ₂.comp (Subgroup.inclusion h)) x)
    (hD : ∀ g : G, x * g * x⁻¹ ∈ K₁ → g ∈ K₂ → g ∈ K₂') : Intertwines ρ₁ ρ₂ x := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨⟨f.toLinearMap, fun d => ?_⟩, fun h0 => hf ?_⟩
  · let d' : intertwiningDomain K₁ K₂' x := ⟨d, d.2.1, hD d d.2.1 d.2.2⟩
    exact f.isIntertwining' d'
  · apply IntertwiningMap.ext
    exact congrArg (fun m : intertwiningSpace ρ₁ ρ₂ x => m.toLinearMap) h0

/-- Intertwining at the identity with a representation of an ambient subgroup `Γ` gives a nonzero
map of representations of the corresponding subgroup of `Γ`. -/
theorem exists_intertwiningMap_toAmbient_of_intertwines_one {Γ M : Subgroup G} (hM : M ≤ Γ)
    (τ : Representation ℂ M X) (π : Representation ℂ Γ Y) (h : Intertwines τ π 1) :
    ∃ f : (toAmbient hM τ).IntertwiningMap (π.comp (M.subgroupOf Γ).subtype), f ≠ 0 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨f.toLinearMap, fun l => ?_⟩, fun h0 => hf ?_⟩
  · let d : intertwiningDomain M Γ 1 := ⟨((l : Γ) : G),
      (mem_intertwiningDomain).2 ⟨by simpa using (Subgroup.mem_subgroupOf.mp l.2), (l : Γ).2⟩⟩
    have h1 : intertwiningDomainConj M Γ 1 d = Subgroup.subgroupOfEquivOfLe hM l :=
      Subtype.ext (by simp [d])
    have h2 := f.isIntertwining' d
    change f.toLinearMap ∘ₗ τ (intertwiningDomainConj M Γ 1 d) =
      π (intertwiningDomainIncl M Γ 1 d) ∘ₗ f.toLinearMap at h2
    rw [h1] at h2
    exact h2
  · apply IntertwiningMap.ext
    exact congrArg (fun m : (toAmbient hM τ).IntertwiningMap
      (π.comp (M.subgroupOf Γ).subtype) => m.toLinearMap) h0

end Generic

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  {ψF : AddChar F ℂ}

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A simple summand of the restriction to `J¹(β, 𝔄)` of a representation of a subgroup `Γ`,
trivial on a deep unit group and receiving the simple character, is the Heisenberg
representation. -/
theorem heisenberg_equiv_of_summand (L₂ : LatticeChain 𝒪[F] F V)
    (L₁ : LatticeChain 𝒪[F] F V) (n₁ : ℤ) (β₁ : A) (tail₁ : List A)
    {θ₁ : simpleHGroup L₁ n₁ β₁ tail₁ 1 →* ℂˣ} {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁]
    (η₁ : Representation ℂ (simpleJGroup L₁ n₁ β₁ tail₁ 1) W₁)
    {Γ : Subgroup G} {Y : Type uY} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (huniq₁ : ∀ (W' : Type uY) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup L₁ n₁ β₁ tail₁ 1) W'),
        IsHeisenbergRepresentation L₁ n₁ β₁ tail₁ θ₁ ρ → Nonempty (ρ.Equiv η₁))
    (hJ₁Γ : simpleJGroup L₁ n₁ β₁ tail₁ 1 ≤ Γ) (π : Representation ℂ Γ Y) {k : ℕ}
    (htriv : ∀ x ∈ (L₂.unitFiltration k).subgroupOf Γ, π x = 1)
    (hH₁Γ : simpleHGroup L₁ n₁ β₁ tail₁ 1 ≤ Γ)
    (hLH : (simpleHGroup L₁ n₁ β₁ tail₁ 1).subgroupOf Γ ≤
      (simpleJGroup L₁ n₁ β₁ tail₁ 1).subgroupOf Γ)
    (S : Subrepresentation (π.comp ((simpleJGroup L₁ n₁ β₁ tail₁ 1).subgroupOf Γ).subtype))
    (hS : Representation.IsIrreducible (V := S.toSubmodule) S.toRepresentation)
    (hf : ∃ f : (toAmbient hH₁Γ (characterRepresentation θ₁)).IntertwiningMap
      (S.toRepresentation.comp (Subgroup.inclusion hLH)), f ≠ 0) :
    Nonempty ((toAmbient hJ₁Γ η₁).Equiv S.toRepresentation) := by
  classical
  obtain ⟨f, hf⟩ := hf
  let H' : Subgroup Γ := (simpleJGroup L₁ n₁ β₁ tail₁ 1).subgroupOf Γ
  let eH : H' ≃* simpleJGroup L₁ n₁ β₁ tail₁ 1 := Subgroup.subgroupOfEquivOfLe hJ₁Γ
  let eL : (simpleHGroup L₁ n₁ β₁ tail₁ 1).subgroupOf Γ ≃* simpleHGroup L₁ n₁ β₁ tail₁ 1 :=
    Subgroup.subgroupOfEquivOfLe hH₁Γ
  let ρ : Representation ℂ (simpleJGroup L₁ n₁ β₁ tail₁ 1) S.toSubmodule :=
    S.toRepresentation.comp eH.symm.toMonoidHom
  have hρ : IsHeisenbergRepresentation (W := S.toSubmodule) L₁ n₁ β₁ tail₁ θ₁ ρ := by
    refine ⟨inferInstance, ⟨L₂, k, fun g hg => ?_⟩, ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      apply Subtype.ext
      change π (H'.subtype (eH.symm g)) v.1 = v.1
      rw [htriv _ hg]
      rfl
    · exact Langlands.CuspidalSupport.JacquetLength.isIrreducible_comp eH.symm.toMonoidHom
        eH.symm.surjective hS
    · refine ⟨⟨f.toLinearMap, fun h => ?_⟩, fun h0 => hf ?_⟩
      · exact f.isIntertwining' (eL.symm h)
      · apply Representation.IntertwiningMap.ext
        exact congrArg (fun m : Representation.IntertwiningMap (characterRepresentation θ₁)
          (ρ.comp (Subgroup.inclusion (simpleHGroup_le_simpleJGroup L₁ n₁ β₁ tail₁ 1))) =>
            m.toLinearMap) h0
  obtain ⟨e⟩ := huniq₁ S.toSubmodule ρ hρ
  refine ⟨Representation.Equiv.mk e.symm.toLinearEquiv fun h => ?_⟩
  have he := e.symm.toIntertwiningMap.isIntertwining' (eH h)
  change e.symm.toLinearMap ∘ₗ η₁ (eH h) = S.toRepresentation (eH.symm (eH h)) ∘ₗ
    e.symm.toLinearMap at he
  rw [MulEquiv.symm_apply_apply] at he
  exact he

set_option maxHeartbeats 8000000 in
/-- **BK93 (5.2.5), existence, for nested orders.** Let `[𝔄ᵢ, nᵢ, 0, β]` be simple strata with the
same element, every lattice of the chain of `𝔄₁` being a lattice of the chain of `𝔄₂`, and let
`θ₁`, `θ₂` be simple characters agreeing on `H¹₁ ∩ H¹₂`. Let `ηᵢ` be representations of `J¹ᵢ` over
`θᵢ` with the properties of BK93 (5.1.1) listed as hypotheses. Let `κ₁` be a representation of
`J₁` restricting to `η₁` on `J¹₁` and intertwined by `B^×`. Then `η₂` extends to a representation
`κ₂` of `J₂` such that, in `Γ = U(𝔅₂) U¹(𝔄₂)`, the representations induced from `κ₁` restricted
to `U(𝔅₂) J¹₁` and from `κ₂` are equivalent. -/
theorem exists_nested_extension_inducing (hψ : IsBKAdditiveCharacter ψF)
    (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b) (hr₁ : S₁.r = 0) (hr₂ : S₂.r = 0)
    (hs₁ : S₁.IsSimple) (hs₂ : S₂.IsSimple) (q₁ : S₁.DefiningSequenceChoice)
    (q₂ : S₂.DefiningSequenceChoice)
    (href : ∀ i, ∃ j, S₂.chain.lattice j = S₁.chain.lattice i)
    {θ₁ : simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1 →* ℂˣ}
    {θ₂ : simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1 →* ℂˣ}
    (hθ₁ : θ₁ ∈ simpleCharacters ψF S₁.chain S₁.n S₁.b q₁.tail 0)
    (hθ₂ : θ₂ ∈ simpleCharacters ψF S₂.chain S₂.n S₂.b q₂.tail 0)
    (hagree : ∀ (h : simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1)
      (hh : (h : G) ∈ simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1), θ₁ h = θ₂ ⟨h, hh⟩)
    {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    {X : Type uX} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (η₁ : Representation ℂ (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W₁)
    (η₂ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W₂)
    (hirr₁ : η₁.IsIrreducible)
    (huniq₁ : ∀ (W' : Type (max uV uW₂)) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W'),
        IsHeisenbergRepresentation S₁.chain S₁.n S₁.b q₁.tail θ₁ ρ → Nonempty (ρ.Equiv η₁))
    (huniq₂ : ∀ (W' : Type uV) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W'),
        IsHeisenbergRepresentation S₂.chain S₂.n S₂.b q₂.tail θ₂ ρ → Nonempty (ρ.Equiv η₂))
    (huniq₂' : ∀ (W' : Type (max uV uX)) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W'),
        IsHeisenbergRepresentation S₂.chain S₂.n S₂.b q₂.tail θ₂ ρ → Nonempty (ρ.Equiv η₂))
    (hscalar₁ : ∀ h : simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1,
      η₁ (Subgroup.inclusion (simpleHGroup_le_simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) h) =
        (θ₁ h : ℂ) • LinearMap.id)
    (hscalar₂ : ∀ h : simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1,
      η₂ (Subgroup.inclusion (simpleHGroup_le_simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) h) =
        (θ₂ h : ℂ) • LinearMap.id)
    (hdim₁ : Module.finrank ℂ W₁ ^ 2 = (simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
      (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1))
    (hdim₂ : Module.finrank ℂ W₂ ^ 2 = (simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex
      (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1))
    (hsupp₁ : representationSelfIntertwining η₁ =
      ((simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set G) *
        (centralizerUnitGroup S₁.b : Set G)) * (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set G))
    (hsupp₂ : representationSelfIntertwining η₂ =
      ((simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 : Set G) *
        (centralizerUnitGroup S₂.b : Set G)) * (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 : Set G))
    (hline₁ : ∀ y ∈ centralizerUnitGroup S₁.b,
      Module.finrank ℂ (intertwiningSpace η₁ η₁ y) = 1)
    (κ₁ : Representation ℂ (simpleJ S₁.chain S₁.n S₁.b q₁.tail) X)
    (hκ₁ : Nonempty (Representation.Equiv
      (κ₁.comp (Subgroup.inclusion (simpleJGroup_one_le_simpleJ S₁.chain S₁.n S₁.b q₁.tail))) η₁))
    (hκ₁I : ∀ y ∈ centralizerUnitGroup S₁.b, Intertwines κ₁ κ₁ y) :
    ∃ κ₂ : Representation ℂ (simpleJ S₂.chain S₂.n S₂.b q₂.tail) W₂,
      κ₂.comp (Subgroup.inclusion (simpleJGroup_one_le_simpleJ S₂.chain S₂.n S₂.b q₂.tail)) =
        η₂ ∧
      ∀ (hPJ : relativeUnitFiltration S₂.chain S₁.b 0 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
          ≤ simpleJ S₁.chain S₁.n S₁.b q₁.tail)
        (hPΓ : relativeUnitFiltration S₂.chain S₁.b 0 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
          ≤ relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1)
        (hJΓ : simpleJ S₂.chain S₂.n S₂.b q₂.tail ≤
          relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1),
        Nonempty (Representation.Equiv
          (coind ((relativeUnitFiltration S₂.chain S₁.b 0 ⊔
              simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).subgroupOf
            (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1)).subtype
            (toAmbient hPΓ (κ₁.comp (Subgroup.inclusion hPJ))))
          (coind ((simpleJ S₂.chain S₂.n S₂.b q₂.tail).subgroupOf
            (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1)).subtype
            (toAmbient hJΓ κ₂))) := by
  classical
  -- the groups
  let J1₁ := simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
  let J₁ := simpleJ S₁.chain S₁.n S₁.b q₁.tail
  let J1₂ := simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1
  let J₂ := simpleJ S₂.chain S₂.n S₂.b q₂.tail
  let H1₂ := simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1
  let U0₂ := relativeUnitFiltration S₂.chain S₁.b 0
  let U1₂ := relativeUnitFiltration S₂.chain S₁.b 1
  let Γ₁ := S₂.chain.unitFiltration 1
  let Γ := U0₂ ⊔ Γ₁
  let P := U0₂ ⊔ J1₁
  let Q := U1₂ ⊔ J1₁
  have hA : S₂.chain.endFiltration 0 ≤ S₁.chain.endFiltration 0 := fun x hx =>
    S₁.chain.mem_order_iff_mem_endFiltration.1
      ((LatticeChain.refinement_order_endFiltration_bounds href).1
        (S₂.chain.mem_order_iff_mem_endFiltration.2 hx))
  have hP : S₁.chain.endFiltration 1 ≤ S₂.chain.endFiltration 1 :=
    (LatticeChain.refinement_order_endFiltration_bounds href).2
  obtain ⟨h00, -⟩ := LatticeChain.refinement_unitFiltration_bounds href
  have hΓ₁ : S₁.chain.unitFiltration 1 ≤ Γ₁ :=
    LatticeChain.unitFiltration_le_of_endFiltration_le S₂.chain S₁.chain le_rfl hP
  have hJ₁Γ₁ : J1₁ ≤ Γ₁ := (simpleJGroup_le_unitFiltration S₁.chain S₁.n S₁.b q₁.tail 1).trans hΓ₁
  have hJ1₂Γ₁ : J1₂ ≤ Γ₁ := simpleJGroup_le_unitFiltration S₂.chain S₂.n S₂.b q₂.tail 1
  have hH1₂J1₂ : H1₂ ≤ J1₂ := simpleHGroup_le_simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1
  have hQΓ₁ : Q ≤ Γ₁ := sup_le inf_le_right hJ₁Γ₁
  have hJ1₁J₁ : J1₁ ≤ J₁ := simpleJGroup_one_le_simpleJ S₁.chain S₁.n S₁.b q₁.tail
  have hU0₂J₁ : U0₂ ≤ J₁ := fun g hg =>
    relativeUnitFiltration_le_simpleJ S₁.chain S₁.n S₁.b q₁.tail ⟨hg.1, h00 hg.2⟩
  have hU12 : U1₂ ≤ U0₂ := fun g hg =>
    ⟨hg.1, S₂.chain.unitFiltration_antitone (Nat.zero_le 1) hg.2⟩
  have hPJ₁ : P ≤ J₁ := sup_le hU0₂J₁ hJ1₁J₁
  have hQP : Q ≤ P := sup_le_sup_right hU12 _
  have hQJ₁ : Q ≤ J₁ := hQP.trans hPJ₁
  have hΓ₁Γ : Γ₁ ≤ Γ := le_sup_right
  have hPΓ : P ≤ Γ := sup_le le_sup_left (hJ₁Γ₁.trans hΓ₁Γ)
  have hU0b : relativeUnitFiltration S₂.chain S₂.b 0 = U0₂ := by
    change relativeUnitFiltration S₂.chain S₂.b 0 = relativeUnitFiltration S₂.chain S₁.b 0
    rw [hb]
  have hJ₂ : J₂ = U0₂ ⊔ J1₂ := by
    rw [← hU0b]
    exact simpleJ_eq_relativeUnitFiltration_sup S₂ hr₂ hs₂ q₂
  have hJ1₂J₂ : J1₂ ≤ J₂ := simpleJGroup_one_le_simpleJ S₂.chain S₂.n S₂.b q₂.tail
  have hJ₂Γ : J₂ ≤ Γ := by
    rw [hJ₂]
    exact sup_le le_sup_left (hJ1₂Γ₁.trans hΓ₁Γ)
  have hHΓ : H1₂ ≤ Γ := (hH1₂J1₂.trans hJ1₂Γ₁).trans hΓ₁Γ
  have hJ1₂Γ : J1₂ ≤ Γ := hJ1₂Γ₁.trans hΓ₁Γ
  have hΓU0 : Γ ≤ S₂.chain.unitFiltration 0 :=
    sup_le inf_le_right (S₂.chain.unitFiltration_antitone (Nat.zero_le 1))
  have hK₁ := ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).2.2.1 1).2
  have hnorm₁ : U0₂ ≤ Subgroup.normalizer (J1₁ : Set G) :=
    relativeUnitFiltration_le_normalizer_simpleJGroup hA S₁.n S₁.b q₁.tail hK₁ 0
  -- Step 1: the extension `η̂` of `η₁` to `U¹(𝔅₂) J¹₁` and its intertwining
  obtain ⟨ηh, hηh, hcoind⟩ := exists_heisenberg_extension_of_inducing hψ S₁ S₂ hb hr₁ hr₂ hs₁ hs₂
    q₁ q₂ hA hP hθ₂ hagree η₁ η₂ huniq₁ huniq₂ hscalar₂ hdim₁ hdim₂ hsupp₁
  obtain ⟨Ec⟩ := hcoind hJ1₂Γ₁ hQΓ₁
  have hsupp₂' : ∀ y ∈ centralizerUnitGroup S₂.b, Intertwines η₂ η₂ y := by
    intro y hy
    change y ∈ representationSelfIntertwining η₂
    rw [hsupp₂]
    exact ⟨1 * y, ⟨1, one_mem _, y, hy, rfl⟩, 1, one_mem _, by group⟩
  have hηhI : ∀ y ∈ centralizerUnitGroup S₁.b, Intertwines ηh ηh y := fun y hy =>
    centralizer_intertwines_heisenberg_extension hψ S₁ S₂ hb hs₂ q₁ q₂ hP hθ₁ hθ₂ η₁ η₂
      hscalar₁ hscalar₂ hsupp₁.subset hsupp₂' ηh hηh hJ1₂Γ₁ hQΓ₁ ⟨Ec⟩ y hy
  -- Step 2: `κ₁` restricted to `U¹(𝔅₂) J¹₁` is `η̂` (BK93 (5.1.18))
  obtain ⟨eκ⟩ := hκ₁
  have eQ : Nonempty (Representation.Equiv ηh (κ₁.comp (Subgroup.inclusion hQJ₁))) := by
    refine equiv_of_centralizer_intertwined_extensions S₁ S₂ hb hr₁ hs₁ hs₂ q₁ href ηh
      (κ₁.comp (Subgroup.inclusion hQJ₁)) ?_ ?_ ?_ hηhI
      (fun y hy => (hκ₁I y hy).restrict hQJ₁ hQJ₁)
    · rw [hηh]
      exact hirr₁
    · rw [hηh]
      exact eκ.symm
    · intro y hy
      rw [hηh]
      exact hline₁ y hy
  obtain ⟨eQ⟩ := eQ
  -- Step 3: an element of `U¹(𝔄₂)` intertwines `θ₂` with `κ₁` on `U(𝔅₂) J¹₁`
  let τ := characterRepresentation θ₂
  have h1 : Intertwines τ η₂ 1 :=
    intertwines_character_heisenberg_one hψ S₂.chain S₂.n S₂.b q₂.tail hθ₂ η₂ huniq₂ θ₂
      (fun h hh => rfl)
  have h2 : Intertwines τ (coind (J1₂.subgroupOf Γ₁).subtype (toAmbient hJ1₂Γ₁ η₂)) 1 :=
    (intertwines_coind_iff hJ1₂Γ₁ τ η₂ 1).mpr ⟨1, one_mem _, by simpa using h1⟩
  have h3 : Intertwines τ (coind (Q.subgroupOf Γ₁).subtype (toAmbient hQΓ₁ ηh)) 1 :=
    h2.of_equiv (Representation.Equiv.refl _) Ec
  obtain ⟨u, hu, hu'⟩ := (intertwines_coind_iff hQΓ₁ τ ηh 1).mp h3
  rw [one_mul] at hu'
  have h4 : Intertwines τ ((κ₁.comp (Subgroup.inclusion hPJ₁)).comp (Subgroup.inclusion hQP)) u :=
    hu'.of_equiv (Representation.Equiv.refl _) eQ
  have h5 : Intertwines τ (κ₁.comp (Subgroup.inclusion hPJ₁)) u := by
    refine Intertwines.of_comp_inclusion_right hQP h4 fun g hg hgP => ?_
    have hgΓ₁ : g ∈ Γ₁ := by
      have := mul_mem (mul_mem (inv_mem hu) ((hH1₂J1₂.trans hJ1₂Γ₁) hg)) hu
      simpa [mul_assoc] using this
    have hgP' : g ∈ (U0₂ : Set G) * (J1₁ : Set G) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right U0₂ J1₁ hnorm₁]
      exact hgP
    obtain ⟨v, hv, j, hj, rfl⟩ := hgP'
    have hvΓ₁ : v ∈ Γ₁ := by
      have := mul_mem hgΓ₁ (inv_mem (hJ₁Γ₁ hj))
      simpa using this
    exact mul_mem (Subgroup.mem_sup_left ⟨hv.1, hvΓ₁⟩) (Subgroup.mem_sup_right hj)
  -- Step 4: `θ₂` occurs in the restriction of the induced representation
  let σ := κ₁.comp (Subgroup.inclusion hPJ₁)
  have h6 : Intertwines τ (coind (P.subgroupOf Γ).subtype (toAmbient hPΓ σ)) 1 :=
    (intertwines_coind_iff hPΓ τ σ 1).mpr ⟨u, hΓ₁Γ hu, by simpa using h5⟩
  have hα := exists_intertwiningMap_toAmbient_of_intertwines_one hHΓ τ _ h6
  -- Step 5: the comparison in `Γ`
  obtain ⟨hdeg, hPfin, hJfin⟩ := relIndex_nestedInduction_mul_dimension_eq S₁ S₂ hb hr₁ hr₂ hs₁
    hs₂ q₁ q₂ href (d₁ := Module.finrank ℂ X) (d₂ := Module.finrank ℂ W₂)
    (by rw [eκ.toLinearEquiv.finrank_eq]; exact hdim₁) hdim₂
  let H' : Subgroup Γ := J1₂.subgroupOf Γ
  let A' : Subgroup Γ := J₂.subgroupOf Γ
  let P' : Subgroup Γ := P.subgroupOf Γ
  let L' : Subgroup Γ := H1₂.subgroupOf Γ
  let : A'.FiniteIndex := ⟨hJfin⟩
  let : P'.FiniteIndex := ⟨hPfin⟩
  have hHA : H' ≤ A' := fun x hx => hJ1₂J₂ hx
  have hLH : L' ≤ H' := fun x hx => hH1₂J1₂ hx
  let η' := toAmbient hJ1₂Γ η₂
  let σ' := toAmbient hPΓ σ
  let α' := toAmbient hHΓ τ
  -- triviality on a deep unit group
  obtain ⟨k, hk, hkH, hktriv⟩ := exists_unitFiltration_heisenberg_trivial hψ S₁.chain S₁.n
    S₁.b q₁.tail hθ₁ η₁ hscalar₁
  obtain ⟨m, hm, hmk⟩ := LatticeChain.exists_unitFiltration_le S₁.chain S₂.chain hk
  have hmΓ : S₂.chain.unitFiltration m ≤ Γ :=
    (S₂.chain.unitFiltration_antitone hm).trans hΓ₁Γ
  let Nm : Subgroup Γ := (S₂.chain.unitFiltration m).subgroupOf Γ
  let : Nm.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hmΓ).mpr
    (hΓU0.trans (unitFiltration_zero_le_normalizer_unitFiltration S₂.chain m))
  have hκ₁triv : ∀ g : J₁, (g : G) ∈ S₂.chain.unitFiltration m → κ₁ g = 1 := by
    intro g hg
    have hgJ : (g : G) ∈ J1₁ := (simpleHGroup_le_simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1)
      (hkH (hmk hg))
    have hη := hktriv ⟨g, hgJ⟩ (hmk hg)
    apply LinearMap.ext
    intro v
    apply eκ.toLinearEquiv.injective
    have he := Representation.IntertwiningMap.isIntertwining _ _ eκ.toIntertwiningMap
      ⟨g, hgJ⟩ v
    change eκ (κ₁ ⟨g, _⟩ v) = η₁ ⟨g, hgJ⟩ (eκ v) at he
    rw [hη] at he
    change eκ (κ₁ g v) = eκ v
    exact he
  have htriv : ∀ x ∈ Nm, coind P'.subtype σ' x = 1 := by
    intro x hx
    refine coind_eq_one_of_normal σ' (fun y hy => ⟨?_, ?_⟩) hx
    · exact Subgroup.mem_sup_right ((simpleHGroup_le_simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1)
        (hkH (hmk hy)))
    · exact hκ₁triv _ hy
  have hNH : (Nm.subgroupOf H').FiniteIndex := by
    constructor
    change Nm.relIndex H' ≠ 0
    rw [Subgroup.relIndex_subgroupOf hJ1₂Γ]
    exact (unitFiltration_subgroupOf_simpleJGroup_finiteIndex S₂.chain S₂.n S₂.b q₂.tail
      hm).index_ne_zero
  have hsem : IsSemisimpleModule ℂ[H'] (Representation.asModule
      ((coind P'.subtype σ').comp H'.subtype)) :=
    isSemisimpleModule_of_trivial_on_finiteIndex _ (Nm.subgroupOf H')
      (fun x hx => htriv _ hx)
  let : FiniteDimensional ℂ (coindV P'.subtype σ') := finiteDimensional_coind_of_finiteIndex σ'
  have huniq : ∀ S : Subrepresentation ((coind P'.subtype σ').comp H'.subtype),
      Representation.IsIrreducible (V := S.toSubmodule) S.toRepresentation →
      (∃ f : α'.IntertwiningMap (S.toRepresentation.comp (Subgroup.inclusion hLH)), f ≠ 0) →
      Nonempty (η'.Equiv S.toRepresentation) := fun S hS hf =>
    heisenberg_equiv_of_summand S₂.chain S₂.chain S₂.n S₂.b q₂.tail η₂ huniq₂' hJ1₂Γ
      (coind P'.subtype σ') htriv hHΓ hLH S hS hf
  have hsupport : ∀ x : Γ, Intertwines η' η' x → x ∈ A' := by
    intro x hx
    have hxG := (intertwines_toAmbient_iff hJ1₂Γ hJ1₂Γ η₂ η₂ x).mp hx
    have hmem : (x : G) ∈ ((J1₂ : Set G) * (centralizerUnitGroup S₂.b : Set G)) *
        (J1₂ : Set G) := by
      rw [← hsupp₂]
      exact hxG
    obtain ⟨y, hy, j', hj', hyx⟩ := hmem
    obtain ⟨j, hj, c, hc, rfl⟩ := hy
    have hcΓ : c ∈ Γ := by
      have he : c = j⁻¹ * (x : G) * j'⁻¹ := by rw [← hyx]; group
      rw [he]
      exact mul_mem (mul_mem (inv_mem (hJ1₂Γ hj)) x.2) (inv_mem (hJ1₂Γ hj'))
    have hcJ : c ∈ J₂ := relativeUnitFiltration_le_simpleJ S₂.chain S₂.n S₂.b q₂.tail
      ⟨hc, hΓU0 hcΓ⟩
    change (x : G) ∈ J₂
    rw [← hyx]
    exact mul_mem (mul_mem (hJ1₂J₂ hj) hcJ) (hJ1₂J₂ hj')
  have hdegree : P'.index * Module.finrank ℂ X = A'.index * Module.finrank ℂ W₂ := hdeg
  obtain ⟨κ', hκ', ⟨E⟩⟩ := exists_extension_of_inducing_comparison_of_map hHA hLH η' σ' α' hα
    hsem huniq hsupport hdegree
  -- Step 6: back to `J₂`
  let eA : A' ≃* J₂ := Subgroup.subgroupOfEquivOfLe hJ₂Γ
  let κ₂ := κ'.comp eA.symm.toMonoidHom
  have hκeq : toAmbient hJ₂Γ κ₂ = κ' := by
    apply MonoidHom.ext
    intro a
    change κ' (eA.symm (eA a)) = κ' a
    rw [MulEquiv.symm_apply_apply]
  refine ⟨κ₂, ?_, fun _ _ _ => ?_⟩
  · apply MonoidHom.ext
    intro j
    have h := congrArg (fun r : Representation ℂ H' W₂ =>
      r ((Subgroup.subgroupOfEquivOfLe hJ1₂Γ).symm j)) hκ'
    change κ' (Subgroup.inclusion hHA ((Subgroup.subgroupOfEquivOfLe hJ1₂Γ).symm j)) =
      η₂ ((Subgroup.subgroupOfEquivOfLe hJ1₂Γ) ((Subgroup.subgroupOfEquivOfLe hJ1₂Γ).symm j)) at h
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  · rw [hκeq]
    exact ⟨E⟩

end Langlands.BushnellKutzko
