import Langlands.BushnellKutzko.PositiveZeroSplitType
import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerChain
import Langlands.BushnellKutzko.SplitTypeJacquet.MaximalQuotient
import Langlands.BushnellKutzko.SplitTypeJacquet.ProductQuotient

/-! # Finite quotient of `J` for a maximal centralizer order -/

noncomputable section

open ValuativeRel Langlands.GeneralLinear
open scoped Pointwise

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  [FiniteDimensional F E] [ValuativeRel E] [IsDiscreteValuationRing (subfieldIntegers F E)]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x)

section Units

variable (D : LatticeChain 𝒪[F] F V) (hD : ∀ t : Eˣ, subfieldUnits F E V t ∈ D.stabilizer)
  {β : E} {b : Module.End F V} (hb : subfieldEmbedding F E V β = b)
  (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)

/-- Restriction of scalars on the unit filtration of a chain over the valuation ring of `E`. -/
def centralizerUnitEquiv (i : ℕ) :
    (centralizerChain φ hφ D hD).unitFiltration i ≃* relativeUnitFiltration D b i :=
  (MulEquiv.subgroupCongr (centralizerChain_unitFiltration φ hφ D hD i)).trans
    ((D.relativeUnitFiltrationEquiv hD hβ i).trans (MulEquiv.subgroupCongr (by rw [hb])))

@[simp] theorem coe_centralizerUnitEquiv (i : ℕ) (g : (centralizerChain φ hφ D hD).unitFiltration i) :
    (centralizerUnitEquiv φ hφ D hD hb hβ i g).val = relativeEndUnits E g.val := by
  subst b
  rfl

include hb hβ in
/-- Membership in a relative unit group can be tested on the underlying `E`-linear unit. -/
theorem relativeEndUnits_mem_relativeUnitFiltration (g : (Module.End E V)ˣ) (i : ℕ) :
    relativeEndUnits E g ∈ relativeUnitFiltration D b i ↔
      g ∈ (centralizerChain φ hφ D hD).unitFiltration i := by
  constructor
  · intro hg
    obtain ⟨x, hx⟩ := (centralizerUnitEquiv φ hφ D hD hb hβ i).surjective ⟨_, hg⟩
    have h := congrArg Subtype.val hx
    rw [coe_centralizerUnitEquiv] at h
    have hval : x.val = g := by
      apply Units.ext
      exact LinearMap.restrictScalars_injective F (congrArg Units.val h)
    exact hval ▸ x.property
  · intro hg
    let x : (centralizerChain φ hφ D hD).unitFiltration i := ⟨g, hg⟩
    simpa only [coe_centralizerUnitEquiv] using (centralizerUnitEquiv φ hφ D hD hb hβ i x).property

end Units

section Reduction

variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (M : Stratum 𝒪[F] F V) (hM : ∀ t : Eˣ, subfieldUnits F E V t ∈ M.chain.stabilizer)
  {β : E} (hb : subfieldEmbedding F E V β = M.b)
  (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)
  (L : LatticeChain 𝒪[E] E V)
  (hper : (centralizerChain φ hφ M.chain hM).period = 1)
  (h0 : (centralizerChain φ hφ M.chain hM).lattice 0 = L.lattice 0)
  {d : Fin L.period → ℕ}
  (c : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[E] (L.Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ)
  {m : ℕ} (ν : Fin (m + 1) ≃ Σ i : Fin L.period, Fin (d i))

local notation "C" => centralizerChain φ hφ M.chain hM
local notation "U" => relativeUnitFiltration M.chain M.b 0
local notation "U₁" => relativeUnitFiltration M.chain M.b 1
local notation "eU" => centralizerUnitEquiv φ hφ M.chain hM hb hβ 0

/-- Reduction of the maximal relative unit group in the coordinates of the finer chain. -/
def maximalRelativeReduction : U →* GeneralLinear (m + 1) 𝓀[E] :=
  (maximalReduction L (C) hper h0 c hϖ ν).comp (eU).symm.toMonoidHom

local notation "redU" => maximalRelativeReduction φ hφ M hM hb hβ L hper h0 c hϖ ν

theorem maximalRelativeReduction_ker : (redU).ker = (U₁).subgroupOf U := by
  ext x
  let g := (eU).symm x
  have h : x.val = relativeEndUnits E g.val := by
    rw [← coe_centralizerUnitEquiv φ hφ M.chain hM hb hβ 0 g, MulEquiv.apply_symm_apply]
  change maximalReduction L (C) hper h0 c hϖ ν g = 1 ↔ x.val ∈ U₁
  rw [h, relativeEndUnits_mem_relativeUnitFiltration φ hφ M.chain hM hb hβ]
  change g ∈ (maximalReduction L (C) hper h0 c hϖ ν).ker ↔ _
  rw [maximalReduction_ker, Subgroup.mem_subgroupOf]

variable (hr : M.r = 0) (hs : M.IsSimple) (q : M.DefiningSequenceChoice)

local notation "J" => simpleJ M.chain M.n M.b q.tail
local notation "J₁" => simpleJGroup M.chain M.n M.b q.tail 1

private theorem maximalRelativeReduction_kills_simpleJOne : (J₁).subgroupOf U ≤ (redU).ker := by
  rw [maximalRelativeReduction_ker, simpleJOne_subgroupOf_relativeUnits]
  intro g hg
  exact ⟨g.property.1, hg⟩

local notation "hN" => relativeUnits_le_normalizer_simpleJOne M hr hs q
local notation "hK" =>
  maximalRelativeReduction_kills_simpleJOne φ hφ M hM hb hβ L hper h0 c hϖ ν q

/-- Finite quotient of `J` for a period-one centralizer chain. Its coordinates use the basis
of the supplied finer chain at the common zeroth lattice. -/
def maximalJReduction : J →* GeneralLinear (m + 1) 𝓀[E] :=
  (extendProductHom hN redU hK).comp
    (MulEquiv.subgroupCongr (simpleJ_eq_sup M hr hs q)).toMonoidHom

local notation "redJ" => maximalJReduction φ hφ M hM hb hβ L hper h0 c hϖ ν hr hs q

theorem maximalJReduction_apply_relativeUnits (x : U) :
    (redJ) (Subgroup.inclusion (relativeUnitFiltration_le_simpleJ _ _ _ _) x) = (redU) x := by
  exact extendProductHom_apply_left hN redU hK x

theorem maximalJReduction_apply_simpleJOne (x : J₁) :
    (redJ) (Subgroup.inclusion (simpleJGroup_one_le_simpleJ _ _ _ _) x) = 1 := by
  exact extendProductHom_apply_right hN redU hK x

theorem maximalJReduction_surjective : Function.Surjective (redJ) := by
  intro g
  obtain ⟨x, hx⟩ := maximalReduction_surjective L (C) hper h0 c hϖ ν g
  refine ⟨Subgroup.inclusion (relativeUnitFiltration_le_simpleJ _ _ _ _) ((eU) x), ?_⟩
  rw [maximalJReduction_apply_relativeUnits]
  exact (congrArg (maximalReduction L (C) hper h0 c hϖ ν) ((eU).symm_apply_apply x)).trans hx

theorem maximalJReduction_ker : (redJ).ker = (J₁).subgroupOf J := by
  have hk : (redU).ker ≤ (J₁).subgroupOf U := by
    rw [maximalRelativeReduction_ker]
    exact fun _ hg => relativeUnitFiltration_one_le_simpleJOne M q hg
  ext g
  unfold maximalJReduction
  rw [← MonoidHom.comap_ker, extendProductHom_ker hN redU hK hk]
  rfl

/-- Two choices of coordinates at the same zeroth lattice give conjugate reductions of `J`. -/
theorem maximalJReduction_conjugate (L' : LatticeChain 𝒪[E] E V)
    (h0' : (C).lattice 0 = L'.lattice 0) {d' : Fin L'.period → ℕ}
    (c' : ∀ i : Fin L'.period, Module.Basis (Fin (d' i)) 𝓀[E] (L'.Layer ((i : ℕ) : ℤ)))
    (ν' : Fin (m + 1) ≃ Σ i : Fin L'.period, Fin (d' i)) :
    ∃ t : GeneralLinear (m + 1) 𝓀[E], ∀ g : J,
      maximalJReduction φ hφ M hM hb hβ L' hper h0' c' hϖ ν' hr hs q g =
        t⁻¹ * (redJ) g * t := by
  obtain ⟨t, ht⟩ := maximalReduction_conjugate L (C) hper h0 c hϖ ν L' h0' c' ν'
  refine ⟨t, fun g => ?_⟩
  have hg : g.val ∈ ((U ⊔ J₁ : Subgroup (Module.End F V)ˣ) : Set (Module.End F V)ˣ) := by
    rw [← simpleJ_eq_sup M hr hs q]
    exact g.property
  rw [Subgroup.coe_mul_of_left_le_normalizer_right U J₁ hN] at hg
  obtain ⟨u, hu, v, hv, huv⟩ := hg
  let u' : U := ⟨u, hu⟩
  let v' : J₁ := ⟨v, hv⟩
  have heq : g = Subgroup.inclusion (relativeUnitFiltration_le_simpleJ _ _ _ _) u' *
      Subgroup.inclusion (simpleJGroup_one_le_simpleJ _ _ _ _) v' := Subtype.ext huv.symm
  rw [heq, map_mul, map_mul, maximalJReduction_apply_relativeUnits,
    maximalJReduction_apply_relativeUnits, maximalJReduction_apply_simpleJOne,
    maximalJReduction_apply_simpleJOne, mul_one, mul_one]
  exact ht ((eU).symm u')

end Reduction

end Langlands.BushnellKutzko.SplitTypeJacquet
