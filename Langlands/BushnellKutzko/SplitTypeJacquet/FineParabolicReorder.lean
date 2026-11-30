import Langlands.BushnellKutzko.SimpleTypeTopology
import Langlands.BushnellKutzko.SplitTypeJacquet.FineTypeInflation
import Langlands.BushnellKutzko.SplitTypeJacquet.ParabolicMultiplicity

/-! # Reordering parabolic intertwiners in a common maximal quotient -/

noncomputable section

open Representation ValuativeRel Langlands.GeneralLinear Langlands.FiniteGeneralLinear

namespace Langlands.BushnellKutzko.SplitTypeJacquet

set_option quotPrecheck false

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)] {n : ℕ}
  [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]

local notation "V" => (Fin n → F)
local notation "G" => (Module.End F V)ˣ

private local instance endTopology : TopologicalSpace (Module.End F V) :=
  moduleTopology F (Module.End F V)
private local instance endTopologicalRing : IsTopologicalRing (Module.End F V) :=
  IsModuleTopology.isTopologicalRing F (Module.End F V)

variable (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x)
  (M : Stratum 𝒪[F] F (Fin n → F))
  (hM : ∀ t : Eˣ, subfieldUnits F E (Fin n → F) t ∈ M.chain.stabilizer)
  {β : E} (hb : subfieldEmbedding F E (Fin n → F) β = M.b)
  (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)
  (hper : (centralizerChain φ hφ M.chain hM).period = 1)
  (hrM : M.r = 0) (hsM : M.IsSimple) (qM : M.DefiningSequenceChoice)
  {m : ℕ} (hV : Module.finrank E (Fin n → F) = m + 1)

local notation "⟪chain:" A "," hA "⟫" => centralizerChain φ hφ A hA
local notation "⟪layers:" A "," hA "," a "⟫" => transportLayerData φ hφ A hA a
local notation "⟪datum:" A "," hA "," a "⟫" => layerDatumV hV (⟪layers: A,hA,a⟫)
local notation "J" => simpleJ M.chain M.n M.b qM.tail
local notation "J₁" => simpleJGroup M.chain M.n M.b qM.tail 1
local notation "⟪fineP:" A "⟫" => (relativeUnitFiltration A M.b 0 ⊔ J₁ : Subgroup G)
local notation "⟪fineInclusion:" A "," hAM "⟫" => Subgroup.inclusion (fineParabolic_le_maximalJ M A hAM qM)
local notation "ϖ" => unif_irreducible (F := E)
local notation "⟪maxReduction:" A "," hA "," h₀ "," a "⟫" =>
  maximalJReduction φ hφ M hM hb hβ (⟪chain: A,hA⟫) hper h₀ (⟪layers: A,hA,a⟫).basis
    (ϖ) (layerEquivV hV (⟪layers: A,hA,a⟫)) hrM hsM qM
local notation "⟪fineReduction:" A "," hA "," hAM "," h₀ "," a "⟫" =>
  fineParabolicReduction φ hφ M hM hb hβ A hA (⟪chain: A,hA⟫) rfl hAM hper h₀ (⟪layers: A,hA,a⟫).basis
    (ϖ) (layerEquivV hV (⟪layers: A,hA,a⟫)) (layerShapeV hV (⟪layers: A,hA,a⟫))
    (layerEquiv_lt_iffV hV (⟪layers: A,hA,a⟫)) hrM hsM qM

variable (A A' : LatticeChain 𝒪[F] F (Fin n → F))
  (hA : ∀ t : Eˣ, subfieldUnits F E (Fin n → F) t ∈ A.stabilizer)
  (hA' : ∀ t : Eˣ, subfieldUnits F E (Fin n → F) t ∈ A'.stabilizer)
  (hAM : A.unitFiltration 0 ≤ M.chain.unitFiltration 0)
  (hA'M : A'.unitFiltration 0 ≤ M.chain.unitFiltration 0)
  (h₀ : (centralizerChain φ hφ M.chain hM).lattice 0 = (centralizerChain φ hφ A hA).lattice 0)
  (h₀' : (centralizerChain φ hφ M.chain hM).lattice 0 = (centralizerChain φ hφ A' hA').lattice 0)
  (a : (A.subfieldChain E hA).CuspidalLayerData)
  (a' : (A'.subfieldChain E hA').CuspidalLayerData)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem ker_le_fineParabolicRange {B : LatticeChain 𝒪[F] F (Fin n → F)}
    (hBM : B.unitFiltration 0 ≤ M.chain.unitFiltration 0) :
    (J₁).subgroupOf J ≤ (⟪fineInclusion: B,hBM⟫).range := by
  intro j hj
  exact ⟨⟨j.val, Subgroup.mem_sup_right hj⟩, Subtype.ext rfl⟩

set_option maxHeartbeats 1800000 in
/-- A nonzero intertwiner on a fine parabolic pullback persists after changing the fine
chain and the layer factors, provided the multiset of finite cuspidal labels agrees. -/
theorem exists_fineParabolicIntertwiner_of_labels_eq
    (hlabels : (⟪datum: A,hA,a⟫).labels = (⟪datum: A',hA',a'⟫).labels)
    {W X : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [AddCommGroup X] [Module ℂ X]
    (κ : Representation ℂ J W) (hκ : IsSmoothRepresentation κ)
    (π : Representation ℂ G X) (hπ : IsAdmissible π)
    (f : (tprod (κ.comp (⟪fineInclusion: A,hAM⟫)) ((parabolicRep (⟪datum: A,hA,a⟫)).comp
        (⟪fineReduction: A,hA,hAM,h₀,a⟫))).IntertwiningMap (π.comp (⟪fineP: A⟫).subtype)) (hf : f ≠ 0) :
    ∃ f' : (tprod (κ.comp (⟪fineInclusion: A',hA'M⟫)) ((parabolicRep (⟪datum: A',hA',a'⟫)).comp
        (⟪fineReduction: A',hA',hA'M,h₀',a'⟫))).IntertwiningMap (π.comp (⟪fineP: A'⟫).subtype), f' ≠ 0 := by
  let red := ⟪maxReduction: A,hA,h₀,a⟫
  let red' := ⟪maxReduction: A',hA',h₀',a'⟫
  let s := ⟪fineReduction: A,hA,hAM,h₀,a⟫
  let s' := ⟪fineReduction: A',hA',hA'M,h₀',a'⟫
  have hsurj : Function.Surjective red := maximalJReduction_surjective φ hφ M hM hb hβ
    (⟪chain: A,hA⟫) hper h₀ (⟪layers: A,hA,a⟫).basis (ϖ) (layerEquivV hV (⟪layers: A,hA,a⟫)) hrM hsM qM
  have hker : red.ker = (J₁).subgroupOf J := maximalJReduction_ker φ hφ M hM hb hβ
    (⟪chain: A,hA⟫) hper h₀ (⟪layers: A,hA,a⟫).basis (ϖ) (layerEquivV hV (⟪layers: A,hA,a⟫)) hrM hsM qM
  have hopen : IsOpen (red.ker : Set J) := by
    rw [hker]
    exact (isCompact_isOpen_simpleJGroup M.chain M.n M.b qM.tail 1).2.preimage
      continuous_subtype_val
  have hκsm : IsSmooth κ := by
    obtain ⟨D, k, hk⟩ := hκ
    let K : OpenSubgroup J := ⟨(D.unitFiltration k).subgroupOf J,
      (isOpen_unitFiltration D k).preimage continuous_subtype_val⟩
    exact fun v => ⟨K, fun j => LinearMap.congr_fun (hk ⟨j.val.val, j.val.property⟩ j.property) v⟩
  let K := simpleJOpenSubgroup M.chain M.n M.b qM.tail 0
  have hπJ : IsAdmissible (π.comp (J).subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (SmoothRep.of π hπ.1) hπ K
  let := finite_multiplicitySpace_of_isAdmissible κ (π.comp (J).subtype) red hopen hκsm hπJ
  have hs : Function.Surjective s := fineParabolicReduction_surjective φ hφ M hM hb hβ
    A hA (⟪chain: A,hA⟫) rfl hAM hper h₀ (⟪layers: A,hA,a⟫).basis (ϖ) (layerEquivV hV (⟪layers: A,hA,a⟫))
    (layerShapeV hV (⟪layers: A,hA,a⟫)) (layerEquiv_lt_iffV hV (⟪layers: A,hA,a⟫)) hrM hsM qM
  have hs' : Function.Surjective s' := fineParabolicReduction_surjective φ hφ M hM hb hβ
    A' hA' (⟪chain: A',hA'⟫) rfl hA'M hper h₀' (⟪layers: A',hA',a'⟫).basis (ϖ) (layerEquivV hV (⟪layers: A',hA',a'⟫))
    (layerShapeV hV (⟪layers: A',hA',a'⟫)) (layerEquiv_lt_iffV hV (⟪layers: A',hA',a'⟫)) hrM hsM qM
  obtain ⟨t, ht⟩ := maximalJReduction_conjugate φ hφ M hM hb hβ (⟪chain: A,hA⟫) hper h₀
    (⟪layers: A,hA,a⟫).basis (ϖ) (layerEquivV hV (⟪layers: A,hA,a⟫)) hrM hsM qM
    (⟪chain: A',hA'⟫) h₀' (⟪layers: A',hA',a'⟫).basis (layerEquivV hV (⟪layers: A',hA',a'⟫))
  have hc : ((MulAut.conj 1).toMonoidHom.comp ((⟪datum: A,hA,a⟫).shape.parabolic 𝓀[E]).subtype).comp s =
      red.comp (⟪fineInclusion: A,hAM⟫) := by
    apply MonoidHom.ext
    intro p
    change 1 * red ((⟪fineInclusion: A,hAM⟫) p) * 1⁻¹ = red ((⟪fineInclusion: A,hAM⟫) p)
    simp only [one_mul, inv_one, mul_one]
  have hc' : ((MulAut.conj t).toMonoidHom.comp ((⟪datum: A',hA',a'⟫).shape.parabolic 𝓀[E]).subtype).comp s' =
      red.comp (⟪fineInclusion: A',hA'M⟫) := by
    apply MonoidHom.ext
    intro p
    change t * red' ((⟪fineInclusion: A',hA'M⟫) p) * t⁻¹ = red ((⟪fineInclusion: A',hA'M⟫) p)
    have hp := ht ((⟪fineInclusion: A',hA'M⟫) p)
    change red' ((⟪fineInclusion: A',hA'M⟫) p) = t⁻¹ * red ((⟪fineInclusion: A',hA'M⟫) p) * t at hp
    rw [hp]
    group
  exact exists_tprodIntertwiner_of_labels_eq κ (π.comp (J).subtype) red hsurj
    (⟪datum: A,hA,a⟫) (⟪datum: A',hA',a'⟫) hlabels (⟪fineInclusion: A,hAM⟫) s hs 1 hc
    (hker ▸ ker_le_fineParabolicRange M qM hAM) (⟪fineInclusion: A',hA'M⟫) s' hs' t hc'
    (hker ▸ ker_le_fineParabolicRange M qM hA'M) f hf

end Langlands.BushnellKutzko.SplitTypeJacquet
