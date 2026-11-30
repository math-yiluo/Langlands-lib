import Langlands.BushnellKutzko.SplitTypeJacquet.FineDeterminant
import Langlands.BushnellKutzko.SplitTypeJacquet.FineTypeInflation
import Langlands.BushnellKutzko.SplitTypeJacquet.ResidueDeterminant

/-! # Residue determinants on nested simple-stratum groups -/

noncomputable section

open ValuativeRel Langlands.GeneralLinear

namespace Langlands.BushnellKutzko.SplitTypeJacquet

set_option quotPrecheck false

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

set_option maxHeartbeats 1200000 in
/-- The determinant of maximal reduction realizes the residue determinant of the
parameter field of the stratum. -/
theorem maximalJReduction_isResidueDeterminant
    (M : Stratum 𝒪[F] F V) (hr : M.r = 0) (hs : M.IsSimple)
    (q : M.DefiningSequenceChoice) :
    letI : FiniteDimensional F V := M.chain.finiteDimensional
    let E := elementAlgebra M.b
    letI : Field E := hs.1.1.fst.toField
    letI : FiniteDimensional F E := M.chain.finiteDimensional_subfield E
    letI := subfieldIntegers_isDiscreteValuationRing F E
    letI := subfieldIntegers_isFractionRing F E
    letI : TopologicalSpace E :=
      (LocalField.FiniteExtension.normedField F E).toNormedField.toUniformSpace.toTopologicalSpace
    letI : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
    letI : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField F E
    let φ := subfieldIntegerEquiv F E
    let hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x := fun _ => rfl
    let C := centralizerChain φ hφ M.chain hs.1.1.snd
    ∀ (L : LatticeChain 𝒪[E] E V) (hper : C.period = 1) (h₀ : C.lattice 0 = L.lattice 0)
      (d : Fin L.period → ℕ)
      (c : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[E] (L.Layer ((i : ℕ) : ℤ)))
      (ϖ : 𝒪[E]) (hϖ : Irreducible ϖ) (m : ℕ)
      (ν : Fin (m + 1) ≃ Σ i : Fin L.period, Fin (d i)),
    IsSimpleJResidueDeterminant M hs q (determinant.comp
      (maximalJReduction φ hφ M hs.1.1.snd
        (subfieldEmbedding_elementGenerator M.b hs.1.1.fst) (adjoin_elementGenerator M.b)
        L hper h₀ c hϖ ν hr hs q)) := by
  intro E φ hφ C L hper h₀ d c ϖ hϖ m ν
  let : FiniteDimensional F V := M.chain.finiteDimensional
  let : Field E := hs.1.1.fst.toField
  let : FiniteDimensional F E := M.chain.finiteDimensional_subfield E
  let : IsDiscreteValuationRing (subfieldIntegers F E) :=
    subfieldIntegers_isDiscreteValuationRing F E
  let := subfieldIntegers_isFractionRing F E
  let : TopologicalSpace E :=
    (LocalField.FiniteExtension.normedField F E).toNormedField.toUniformSpace.toTopologicalSpace
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField F E
  let hb := subfieldEmbedding_elementGenerator M.b hs.1.1.fst
  let hβ := adjoin_elementGenerator M.b
  let red := maximalJReduction φ hφ M hs.1.1.snd hb hβ L hper h₀ c hϖ ν hr hs q
  change IsSimpleJResidueDeterminant M hs q (determinant.comp red)
  refine ⟨fun j hj => ?_, ⟨Units.mapEquiv (residueEquivE φ).toMulEquiv, fun x hx => ?_⟩⟩
  · have hker := maximalJReduction_ker φ hφ M hs.1.1.snd hb hβ L hper h₀ c hϖ ν hr hs q
    have hj' : j ∈ red.ker := by
      rw [hker]
      exact hj
    change determinant (red j) = 1
    exact (congrArg (determinant : GeneralLinear (m + 1) 𝓀[E] → 𝓀[E]ˣ)
      (MonoidHom.mem_ker.mp hj')).trans (map_one determinant)
  · exact maximalJReduction_det φ hφ M hs.1.1.snd hb hβ L hper h₀ c hϖ ν hr hs q x hx

section Fine

variable {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)] [Module E V] [IsScalarTower F E V]
  (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x)
  (M S : Stratum 𝒪[F] F V) (hM : ∀ t : Eˣ, subfieldUnits F E V t ∈ M.chain.stabilizer)
  {β : E} (hb : subfieldEmbedding F E V β = M.b) (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)
  (hS : ∀ t : Eˣ, subfieldUnits F E V t ∈ S.chain.stabilizer)
  (hSM : S.chain.unitFiltration 0 ≤ M.chain.unitFiltration 0)
  (hMS : M.chain.unitFiltration 1 ≤ S.chain.unitFiltration 1)
  (hper : (centralizerChain φ hφ M.chain hM).period = 1)
  (h₀ : (centralizerChain φ hφ M.chain hM).lattice 0 = (centralizerChain φ hφ S.chain hS).lattice 0)
  (a : (S.chain.subfieldChain E hS).CuspidalLayerData) {m : ℕ} (hV : Module.finrank E V = m + 1)
  (hrM : M.r = 0) (hsM : M.IsSimple) (qM : M.DefiningSequenceChoice)
  (hrS : S.r = 0) (hsS : S.IsSimple) (qS : S.DefiningSequenceChoice) (hbS : S.b = M.b)

local notation "L" => centralizerChain φ hφ S.chain hS
local notation "aₑ" => transportLayerData φ hφ S.chain hS a
local notation "ϖ" => unif_irreducible (F := E)
local notation "ν" => layerEquivV hV (aₑ)
local notation "B" => layerShapeV hV (aₑ)
local notation "hB" => layerEquiv_lt_iffV hV (aₑ)
local notation "U" => relativeUnitFiltration S.chain M.b 0
local notation "Γ" => (U ⊔ S.chain.unitFiltration 1 : Subgroup (Module.End F V)ˣ)
local notation "P" => (U ⊔ simpleJGroup M.chain M.n M.b qM.tail 1 : Subgroup (Module.End F V)ˣ)
local notation "J" => simpleJ S.chain S.n S.b qS.tail
local notation "δM" => determinant.comp (maximalJReduction φ hφ M hM hb hβ (L) hper h₀
  (aₑ).basis (ϖ) (ν) hrM hsM qM)
local notation "δΓ" => fineDeterminant φ hφ M hM hb hβ (L) hper h₀ (aₑ).basis (ϖ) (ν)
  S.chain hS rfl hSM (B) (hB)
local notation "hJΓ" => fineSimpleJ_le_fineProduct M S hrS hsS qS hbS

set_option maxHeartbeats 750000 in
include hMS in
/-- The determinant of fine reduction restricts to the residue determinant on
the finer simple-stratum group. -/
theorem fineDeterminant_isResidueDeterminant (hδM : IsSimpleJResidueDeterminant M hsM qM (δM)) :
    IsSimpleJResidueDeterminant S hsS qS ((δΓ).comp (Subgroup.inclusion (hJΓ))) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · exact fineDeterminant_apply_congruence φ hφ M hM hb hβ (L) hper h₀ (aₑ).basis
      (ϖ) (ν) S.chain hS rfl hSM (B) (hB)
      ⟨j.val, simpleJGroup_le_unitFiltration S.chain S.n S.b qS.tail 1 hj⟩
  · have hrel := (hδM.2.comp_inclusion
      (fineRelativeUnits_le_maximal M S.chain hSM)).comp_parameterCongr (hf' := hsS.1.1.fst) hbS
    have hcompare := fineDeterminant_comp_fineParabolic φ hφ M hM hb hβ (L) hper h₀
      (aₑ).basis (ϖ) (ν) hrM hsM qM S.chain hS rfl hSM (B) (hB) hMS
    let Uₛ := relativeUnitFiltration S.chain S.b 0
    let toU : Uₛ ≃* U := MulEquiv.subgroupCongr
      (congrArg (fun b => relativeUnitFiltration S.chain b 0) hbS)
    have heq :
        ((δΓ).comp (Subgroup.inclusion (hJΓ))).comp
            (Subgroup.inclusion (relativeUnitFiltration_le_simpleJ S.chain S.n S.b qS.tail)) =
          (((δM).comp (Subgroup.inclusion
            (relativeUnitFiltration_le_simpleJ M.chain M.n M.b qM.tail))).comp
            (Subgroup.inclusion (fineRelativeUnits_le_maximal M S.chain hSM))).comp
            toU.toMonoidHom := by
      apply MonoidHom.ext
      intro u
      let p := Subgroup.inclusion (show U ≤ P from le_sup_left) (toU u)
      exact congrArg (fun f : P →* 𝓀[E]ˣ => f p) hcompare
    rw [heq]
    exact hrel

end Fine

end Langlands.BushnellKutzko.SplitTypeJacquet
