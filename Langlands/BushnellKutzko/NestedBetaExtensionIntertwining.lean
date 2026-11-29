import Langlands.BushnellKutzko.CoinductionMackeyIntertwining
import Langlands.BushnellKutzko.LatticeChainUnitComparison
import Langlands.BushnellKutzko.LatticeRefinementBounds
import Langlands.BushnellKutzko.RelativeUnitDoubleCosetProof
import Langlands.BushnellKutzko.SimpleStratumUnitGroups

/-! # Intertwining of a transported extension (BK93 (5.2.7), reduction to the larger order) -/

noncomputable section

open ValuativeRel Representation
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW uX uY

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- A representation satisfying `IsSmoothRepresentation` is trivial on the intersection of
its group with the deep units of any given lattice chain. -/
theorem exists_unitFiltration_trivial_of_smooth {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (L₀ : LatticeChain 𝒪[F] F V) {K : Subgroup G} (ρ : Representation ℂ K W)
    (hρ : IsSmoothRepresentation ρ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ k : K, (k : G) ∈ L₀.unitFiltration m → ρ k = 1 := by
  obtain ⟨L, m, h⟩ := hρ
  obtain ⟨m', hm', hle⟩ := LatticeChain.exists_unitFiltration_le L L₀ (le_max_right m 1)
  exact ⟨m', hm', fun k hk => h k (L.unitFiltration_antitone (le_max_left m 1) (hle hk))⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A representation equivalent to one trivial at an element is trivial there. -/
theorem eq_one_of_equiv {K : Type*} [Group K] {W₁ : Type uW} {W₂ : Type uX}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ρ₁ : Representation ℂ K W₁} {ρ₂ : Representation ℂ K W₂} (e : ρ₁.Equiv ρ₂) {k : K}
    (h : ρ₂ k = 1) : ρ₁ k = 1 := by
  apply LinearMap.ext
  intro v
  apply e.toLinearEquiv.injective
  have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap k v
  change e (ρ₁ k v) = ρ₂ k (e v) at he
  rw [h] at he
  exact he

set_option maxHeartbeats 4000000 in
/-- **BK93 (5.2.7), reduction to the larger order.** For a pair of nested simple strata
with the same `β`, let `η₂` be a smooth representation of `J¹₂` whose self-intertwining lies in
`J¹₂ B^× J¹₂`. Let `κ₁` be a smooth finite-dimensional representation of `J₁` intertwined by
every element of `B^×`. Suppose `κ₂` is a finite-dimensional representation of `J₂` with
`κ₂|J¹₂ ≅ η₂` and the representations of `Γ = U(𝔅₂) U¹(𝔄₂)` induced from `κ₁|U(𝔅₂) J¹₁`
and from `κ₂` are equivalent. Then every element of `B^×` intertwines `κ₂`. -/
theorem centralizer_intertwines_nested_extension (S₁ S₂ : Stratum 𝒪[F] F V)
    (hb : S₂.b = S₁.b) (hr₁ : S₁.r = 0) (hr₂ : S₂.r = 0) (hs₁ : S₁.IsSimple)
    (hs₂ : S₂.IsSimple) (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice)
    (href : ∀ i, ∃ j, S₂.chain.lattice j = S₁.chain.lattice i)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {X : Type uX} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {Y : Type uY} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (η₂ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W)
    (hη₂ : IsSmoothRepresentation η₂)
    (hsupp₂ : representationSelfIntertwining η₂ ⊆
      ((simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 : Set G) *
        (centralizerUnitGroup S₂.b : Set G)) * (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 : Set G))
    (κ₁ : Representation ℂ (simpleJ S₁.chain S₁.n S₁.b q₁.tail) X)
    (hκ₁ : IsSmoothRepresentation κ₁)
    (hκ₁I : ∀ y ∈ centralizerUnitGroup S₁.b, Intertwines κ₁ κ₁ y)
    (κ₂ : Representation ℂ (simpleJ S₂.chain S₂.n S₂.b q₂.tail) Y)
    (hκ₂ : Nonempty (Representation.Equiv
      (κ₂.comp (Subgroup.inclusion (simpleJGroup_one_le_simpleJ S₂.chain S₂.n S₂.b q₂.tail))) η₂))
    (hE : ∀ (hPJ : relativeUnitFiltration S₂.chain S₁.b 0 ⊔
          simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 ≤ simpleJ S₁.chain S₁.n S₁.b q₁.tail)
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
            (toAmbient hJΓ κ₂))))
    (y : G) (hy : y ∈ centralizerUnitGroup S₁.b) : Intertwines κ₂ κ₂ y := by
  classical
  -- the groups
  let J1₁ := simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
  let J₁ := simpleJ S₁.chain S₁.n S₁.b q₁.tail
  let J1₂ := simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1
  let J₂ := simpleJ S₂.chain S₂.n S₂.b q₂.tail
  let U0₂ := relativeUnitFiltration S₂.chain S₁.b 0
  let U1₂ := relativeUnitFiltration S₂.chain S₁.b 1
  let Γ₁ := S₂.chain.unitFiltration 1
  let Γ := U0₂ ⊔ Γ₁
  let P := U0₂ ⊔ J1₁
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
  have hJ1₁J₁ : J1₁ ≤ J₁ := simpleJGroup_one_le_simpleJ S₁.chain S₁.n S₁.b q₁.tail
  have hU0₂J₁ : U0₂ ≤ J₁ := fun g hg =>
    relativeUnitFiltration_le_simpleJ S₁.chain S₁.n S₁.b q₁.tail ⟨hg.1, h00 hg.2⟩
  have hPJ₁ : P ≤ J₁ := sup_le hU0₂J₁ hJ1₁J₁
  have hΓ₁Γ : Γ₁ ≤ Γ := le_sup_right
  have hPΓ : P ≤ Γ := sup_le le_sup_left (hJ₁Γ₁.trans hΓ₁Γ)
  have hU0b : relativeUnitFiltration S₂.chain S₂.b 0 = U0₂ := by
    change relativeUnitFiltration S₂.chain S₂.b 0 = relativeUnitFiltration S₂.chain S₁.b 0
    rw [hb]
  have hJ₂ : J₂ = U0₂ ⊔ J1₂ := by
    rw [← hU0b]
    exact simpleJ_eq_relativeUnitFiltration_sup S₂ hr₂ hs₂ q₂
  have hJ1₂J₂ : J1₂ ≤ J₂ := simpleJGroup_one_le_simpleJ S₂.chain S₂.n S₂.b q₂.tail
  have hU0₂J₂ : U0₂ ≤ J₂ := by rw [hJ₂]; exact le_sup_left
  have hJ₂Γ : J₂ ≤ Γ := by
    rw [hJ₂]
    exact sup_le le_sup_left (hJ1₂Γ₁.trans hΓ₁Γ)
  have hJ1₂Γ : J1₂ ≤ Γ := hJ1₂Γ₁.trans hΓ₁Γ
  have hΓU0 : Γ ≤ S₂.chain.unitFiltration 0 :=
    sup_le inf_le_right (S₂.chain.unitFiltration_antitone (Nat.zero_le 1))
  have hPU0 : P ≤ S₂.chain.unitFiltration 0 := hPΓ.trans hΓU0
  have hJ₂U0 : J₂ ≤ S₂.chain.unitFiltration 0 := hJ₂Γ.trans hΓU0
  have hnormΓ₁ : U0₂ ≤ Subgroup.normalizer (Γ₁ : Set G) :=
    (inf_le_right : U0₂ ≤ S₂.chain.unitFiltration 0).trans
      (unitFiltration_zero_le_normalizer_unitFiltration S₂.chain 1)
  -- finite indices in `Γ`
  obtain ⟨m₁, hm₁, -, hmJ₁⟩ := exists_unitFiltration_le_simpleGroups S₁.chain S₁.n S₁.b q₁.tail
    ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).1 1).1
    ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).1 1).2
  obtain ⟨m₃, hm₃, h₃⟩ := LatticeChain.exists_unitFiltration_le S₁.chain S₂.chain hm₁
  obtain ⟨m₂, hm₂, -, hmJ₂⟩ := exists_unitFiltration_le_simpleGroups S₂.chain S₂.n S₂.b q₂.tail
    ((simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).1 1).1
    ((simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).1 1).2
  let : (P.subgroupOf Γ).FiniteIndex :=
    ⟨fun h0 => S₂.chain.unitFiltration_relIndex_ne_zero_of_le_zero hm₃ hΓU0
      (Subgroup.relIndex_eq_zero_of_le_left ((h₃.trans hmJ₁).trans le_sup_right) h0)⟩
  let : (J₂.subgroupOf Γ).FiniteIndex :=
    ⟨fun h0 => S₂.chain.unitFiltration_relIndex_ne_zero_of_le_zero hm₂ hΓU0
      (Subgroup.relIndex_eq_zero_of_le_left (hmJ₂.trans hJ1₂J₂) h0)⟩
  -- triviality on deep units
  let σ := κ₁.comp (Subgroup.inclusion hPJ₁)
  obtain ⟨k₁, hk₁, hk₁triv⟩ := exists_unitFiltration_trivial_of_smooth S₂.chain κ₁ hκ₁
  have hσT : TrivialOnFiniteIndex σ :=
    ⟨(S₂.chain.unitFiltration k₁).subgroupOf P,
      ⟨S₂.chain.unitFiltration_relIndex_ne_zero_of_le_zero hk₁ hPU0⟩,
      fun g hg => hk₁triv _ hg⟩
  obtain ⟨eκ₂⟩ := hκ₂
  obtain ⟨k₂, hk₂, hk₂triv⟩ := exists_unitFiltration_trivial_of_smooth S₂.chain η₂ hη₂
  let k := max k₂ m₂
  have hk : 1 ≤ k := le_max_of_le_left hk₂
  have hκ₂T : TrivialOnFiniteIndex κ₂ := by
    refine ⟨(S₂.chain.unitFiltration k).subgroupOf J₂,
      ⟨S₂.chain.unitFiltration_relIndex_ne_zero_of_le_zero hk hJ₂U0⟩, fun g hg => ?_⟩
    have hgJ : (g : G) ∈ J1₂ := hmJ₂ (S₂.chain.unitFiltration_antitone (le_max_right _ _) hg)
    have h1 := hk₂triv ⟨g, hgJ⟩ (S₂.chain.unitFiltration_antitone (le_max_left _ _) hg)
    exact eq_one_of_equiv (k := (⟨g, hgJ⟩ : J1₂)) eκ₂ h1
  -- Mackey theory in `Γ`
  obtain ⟨E⟩ := hE hPJ₁ hPΓ hJ₂Γ
  have h1 : Intertwines σ σ y := (hκ₁I y hy).restrict hPJ₁ hPJ₁
  have h2 := (intertwines_coind_coind_iff hPΓ hPΓ σ σ hσT hσT y).mpr
    ⟨1, one_mem _, 1, one_mem _, by simpa only [one_mul, mul_one] using h1⟩
  have h3 := h2.of_equiv E E
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, h4⟩ := (intertwines_coind_coind_iff hJ₂Γ hJ₂Γ κ₂ κ₂ hκ₂T hκ₂T y).mp h3
  have h5 := (h4.restrict hJ1₂J₂ hJ1₂J₂).of_equiv eκ₂ eκ₂
  obtain ⟨z, hz, j₂, hj₂, hzj⟩ := Set.mem_mul.mp (hsupp₂ h5)
  obtain ⟨j₁, hj₁, c, hc, rfl⟩ := Set.mem_mul.mp hz
  -- decompose `γ₁ = u₁ v₁` and `γ₂ = v₂ u₂`
  have hΓmul : (Γ : Set G) = (U0₂ : Set G) * (Γ₁ : Set G) :=
    Subgroup.coe_mul_of_left_le_normalizer_right U0₂ Γ₁ hnormΓ₁
  obtain ⟨u₁, hu₁, v₁, hv₁, hγ₁e⟩ : γ₁ ∈ (U0₂ : Set G) * (Γ₁ : Set G) := by
    rw [← hΓmul]
    exact hγ₁
  obtain ⟨u₂', hu₂', v₂', hv₂', hγ₂e⟩ : γ₂⁻¹ ∈ (U0₂ : Set G) * (Γ₁ : Set G) := by
    rw [← hΓmul]
    exact inv_mem hγ₂
  have hconjΓ₁ : ∀ u ∈ U0₂, ∀ g ∈ Γ₁, u⁻¹ * g * u ∈ Γ₁ := by
    intro u hu g hg
    have := (Subgroup.mem_normalizer_iff''.mp (hnormΓ₁ hu) g).mp hg
    exact this
  -- the element `c' = u₁⁻¹ c u₂'` lies in `B^×` and in `U¹(𝔄₂) y U¹(𝔄₂)`
  let c' := u₁⁻¹ * c * u₂'
  have hc₂ : c ∈ centralizerUnitGroup S₁.b := by rw [← hb]; exact hc
  have hc' : c' ∈ centralizerUnitGroup S₁.b :=
    mul_mem (mul_mem (inv_mem hu₁.1) hc₂) hu₂'.1
  have hceq : c = j₁⁻¹ * (γ₁ * y * γ₂) * j₂⁻¹ := by rw [← hzj]; group
  have hcU : c' ∈ ((Γ₁ : Set G) * {y}) * (Γ₁ : Set G) := by
    refine Set.mem_mul.mpr ⟨(u₁⁻¹ * j₁⁻¹ * u₁) * v₁ * y, Set.mem_mul.mpr
      ⟨(u₁⁻¹ * j₁⁻¹ * u₁) * v₁, mul_mem (hconjΓ₁ u₁ hu₁ _ (inv_mem (hJ1₂Γ₁ hj₁))) hv₁, y, rfl,
        rfl⟩, v₂'⁻¹ * (u₂'⁻¹ * j₂⁻¹ * u₂'), mul_mem (inv_mem hv₂')
          (hconjΓ₁ u₂' hu₂' _ (inv_mem (hJ1₂Γ₁ hj₂))), ?_⟩
    have hγ₂' : γ₂ = v₂'⁻¹ * u₂'⁻¹ := by
      rw [← inv_inv γ₂, ← hγ₂e, mul_inv_rev]
    change (u₁⁻¹ * j₁⁻¹ * u₁) * v₁ * y * (v₂'⁻¹ * (u₂'⁻¹ * j₂⁻¹ * u₂')) =
      u₁⁻¹ * c * u₂'
    rw [hceq, ← hγ₁e, hγ₂']
    group
  have hy₂ : y ∈ centralizerUnitGroup S₂.b := by rw [hb]; exact hy
  have hdc : (((S₂.chain.unitFiltration 1 : Set G) * {y}) *
      (S₂.chain.unitFiltration 1 : Set G)) ∩ (centralizerUnitGroup S₂.b : Set G) =
      ((relativeUnitFiltration S₂.chain S₂.b 1 : Set G) * {y}) *
        (relativeUnitFiltration S₂.chain S₂.b 1 : Set G) :=
    relativeUnitDoubleCoset F V S₂.chain S₂.b hs₂.1.1.fst hs₂.1.1.snd 1 le_rfl y hy₂
  have hc'₂ : c' ∈ centralizerUnitGroup S₂.b := by rw [hb]; exact hc'
  have hcmem : c' ∈ ((relativeUnitFiltration S₂.chain S₂.b 1 : Set G) * {y}) *
      (relativeUnitFiltration S₂.chain S₂.b 1 : Set G) := by
    rw [← hdc]
    exact ⟨hcU, hc'₂⟩
  rw [hb] at hcmem
  obtain ⟨w, hw, w₂, hw₂, hww⟩ := Set.mem_mul.mp hcmem
  obtain ⟨w₁, hw₁, t, ht, rfl⟩ := Set.mem_mul.mp hw
  rw [Set.mem_singleton_iff] at ht
  rw [ht] at hww
  have hU12 : U1₂ ≤ U0₂ := fun g hg =>
    ⟨hg.1, S₂.chain.unitFiltration_antitone (Nat.zero_le 1) hg.2⟩
  let k₁' : J₂ := ⟨w₁⁻¹ * u₁⁻¹ * j₁⁻¹, mul_mem (mul_mem (hU0₂J₂ (hU12 (inv_mem hw₁)))
    (hU0₂J₂ (inv_mem hu₁))) (hJ1₂J₂ (inv_mem hj₁))⟩
  let k₂' : J₂ := ⟨j₂⁻¹ * u₂' * w₂⁻¹, mul_mem (mul_mem (hJ1₂J₂ (inv_mem hj₂))
    (hU0₂J₂ hu₂')) (hU0₂J₂ (hU12 (inv_mem hw₂)))⟩
  have hye : y = (k₁' : G) * (γ₁ * y * γ₂) * k₂' := by
    change y = w₁⁻¹ * u₁⁻¹ * j₁⁻¹ * (γ₁ * y * γ₂) * (j₂⁻¹ * u₂' * w₂⁻¹)
    have hc'e : c' = w₁ * y * w₂ := hww.symm
    change u₁⁻¹ * c * u₂' = w₁ * y * w₂ at hc'e
    have h6 : y = w₁⁻¹ * (u₁⁻¹ * c * u₂') * w₂⁻¹ := by rw [hc'e]; group
    calc y = w₁⁻¹ * (u₁⁻¹ * c * u₂') * w₂⁻¹ := h6
      _ = w₁⁻¹ * u₁⁻¹ * j₁⁻¹ * (γ₁ * y * γ₂) * (j₂⁻¹ * u₂' * w₂⁻¹) := by
        rw [hceq]; group
  rw [hye]
  exact h4.mul_mul k₁' k₂'

end Langlands.BushnellKutzko
