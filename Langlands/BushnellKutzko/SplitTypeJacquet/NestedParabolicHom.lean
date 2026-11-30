import Langlands.BushnellKutzko.SimpleTypeTopology
import Langlands.BushnellKutzko.SplitTypeJacquet.BetaExtensionDeterminantCharacter
import Langlands.BushnellKutzko.SplitTypeJacquet.CompatibleExtensions
import Langlands.BushnellKutzko.SplitTypeJacquet.NestedDeterminant
import Langlands.BushnellKutzko.SplitTypeJacquet.NestedTensorHom
import Langlands.Representation.Induction.PermutationInvariants
import Langlands.Representation.Tensor.ProductFiltration

/-! # Parabolic Hom spaces for nested simple strata -/

noncomputable section

open Representation ValuativeRel Langlands.GeneralLinear Langlands.FiniteGeneralLinear
open Langlands.CuspidalSupport.HomBound (intertwiningMapLinearCongr)

namespace Langlands.BushnellKutzko.SplitTypeJacquet

set_option quotPrecheck false

private theorem finiteModel_apply_eq_one
    {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ξ : Representation ℂ G W) (j : G) (h : ξ j = 1) :
    (FiniteRep.ofRepresentation ξ).ρ j = 1 := by
  let e := FiniteRep.modelEquiv ξ
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
  have he := e.toIntertwiningMap.isIntertwining _ _ j v
  change e (ξ j v) = (FiniteRep.ofRepresentation ξ).ρ j (e v) at he
  rw [h] at he
  exact he.symm

universe uF uE

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "V" => (Fin n → F)
local notation "G" => (Module.End F V)ˣ
local notation "J[" s "," q "]" => simpleJ (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" s "," q "]" => simpleJGroup (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "H₁[" s "," q "]" => simpleHGroup (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q) 1
private local instance endTopology : TopologicalSpace (Module.End F V) :=
  moduleTopology F (Module.End F V)
private local instance endTopologicalRing : IsTopologicalRing (Module.End F V) :=
  IsModuleTopology.isTopologicalRing F (Module.End F V)

section Nested

variable {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x)
  (M S : Stratum 𝒪[F] F (Fin n → F))
  (hM : ∀ t : Eˣ, subfieldUnits F E (Fin n → F) t ∈ M.chain.stabilizer)
  {β : E} (hb : subfieldEmbedding F E (Fin n → F) β = M.b)
  (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)
  (hS : ∀ t : Eˣ, subfieldUnits F E (Fin n → F) t ∈ S.chain.stabilizer)
  (hSM : S.chain.unitFiltration 0 ≤ M.chain.unitFiltration 0)
  (hMS : M.chain.unitFiltration 1 ≤ S.chain.unitFiltration 1)
  (hper : (centralizerChain φ hφ M.chain hM).period = 1)
  (h₀ : (centralizerChain φ hφ M.chain hM).lattice 0 = (centralizerChain φ hφ S.chain hS).lattice 0)
  (a : (S.chain.subfieldChain E hS).CuspidalLayerData)
  {m : ℕ} (hV : Module.finrank E (Fin n → F) = m + 1)
  (hrM : M.r = 0) (hsM : M.IsSimple) (qM : M.DefiningSequenceChoice)
  (hrS : S.r = 0) (hsS : S.IsSimple) (qS : S.DefiningSequenceChoice) (hbS : S.b = M.b)

local notation "L" => centralizerChain φ hφ S.chain hS
local notation "aₑ" => transportLayerData φ hφ S.chain hS a
local notation "ϖ" => unif_irreducible (F := E)
local notation "ν" => layerEquivV hV (aₑ)
local notation "D" => layerDatumV hV (aₑ)
local notation "B" => layerShapeV hV (aₑ)
local notation "hB" => layerEquiv_lt_iffV hV (aₑ)
local notation "U" => relativeUnitFiltration S.chain M.b 0
local notation "Γ" => (U ⊔ S.chain.unitFiltration 1 : Subgroup G)
local notation "P" => (U ⊔ J₁[M,qM] : Subgroup G)
local notation "hPJ" => fineParabolic_le_maximalJ M S.chain hSM qM
local notation "hPΓ" => fineParabolic_le_fineProduct M S.chain qM hMS
local notation "hJΓ" => fineSimpleJ_le_fineProduct M S hrS hsS qS hbS
local notation "redM" => maximalJReduction φ hφ M hM hb hβ (L) hper h₀ (aₑ).basis
  (ϖ) (ν) hrM hsM qM
local notation "redP" => fineParabolicReduction φ hφ M hM hb hβ S.chain hS (L) rfl hSM
  hper h₀ (aₑ).basis (ϖ) (ν) (B) (hB) hrM hsM qM
local notation "δM" => determinant.comp (redM)
local notation "δΓ" => fineDeterminant φ hφ M hM hb hβ (L) hper h₀ (aₑ).basis (ϖ) (ν)
  S.chain hS rfl hSM (B) (hB)
local notation "δS" => (δΓ).comp (Subgroup.inclusion (hJΓ))
local notation "ξΓ" => fineLayerRepresentation φ hφ M hM hb hβ S.chain hS hSM hper h₀ a hV
local notation "eU" => (S.chain.relativeUnitFiltrationEquiv hS hβ 0).trans
  (MulEquiv.subgroupCongr (show relativeUnitFiltration S.chain (subfieldEmbedding F E V β) 0 = U by
    rw [hb]))

section Comparison
variable {W X Y : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (κ : Representation ℂ J[M,qM] W) (σ : Representation ℂ J[S,qS] X)
  (π : Representation ℂ (Module.End F (Fin n → F))ˣ Y)

set_option maxHeartbeats 1100000 in
/-- Compatible coinductions give the parabolic Hom comparison between the fine group and
the pullback in the maximal group. The scalar twist is taken through the same finite
determinant on both sides. -/
def nestedParabolicHomEquiv
    (e : (coind ((P).subgroupOf Γ).subtype ((κ.comp (Subgroup.inclusion (hPJ))).comp
        (Subgroup.subgroupOfEquivOfLe (hPΓ)).toMonoidHom)).Equiv
      (coind (J[S,qS].subgroupOf Γ).subtype
        (σ.comp (Subgroup.subgroupOfEquivOfLe (hJΓ)).toMonoidHom)))
    (χ : 𝓀[E]ˣ →* ℂˣ) :
    (tprod ((Langlands.twist (χ.comp (δM)) κ).comp (Subgroup.inclusion (hPJ)))
        ((parabolicRep (D)).comp (redP))).IntertwiningMap (π.comp (P).subtype) ≃ₗ[ℂ]
      (tprod (Langlands.twist (χ.comp (δS)) σ) ((ξΓ).comp (Subgroup.inclusion (hJΓ)))).IntertwiningMap
        (π.comp J[S,qS].subtype) := by
  have hΓ₀ : Γ ≤ S.chain.unitFiltration 0 :=
    sup_le (fun _ hx => hx.2) (S.chain.unitFiltration_antitone (by decide))
  have hPopen : IsOpen (P : Set G) :=
    Subgroup.isOpen_mono le_sup_right (isCompact_isOpen_simpleJGroup M.chain M.n M.b qM.tail 1).2
  have hJopen : IsOpen (J[S,qS] : Set G) :=
    (isCompact_isOpen_simpleJ S.chain S.n S.b qS.tail).2
  have hΓopen : IsOpen (Γ : Set G) := Subgroup.isOpen_mono le_sup_right
    (isOpen_unitFiltration S.chain 1)
  have hcpt := (isCompact_unitFiltration_zero S.chain).of_isClosed_subset
    ((Γ).isClosed_of_isOpen hΓopen) hΓ₀
  let : ((P).subgroupOf Γ).FiniteIndex :=
    Langlands.Induction.finiteIndex_subgroupOf_of_isCompact hPopen hcpt
  let : (J[S,qS].subgroupOf Γ).FiniteIndex :=
    Langlands.Induction.finiteIndex_subgroupOf_of_isCompact hJopen hcpt
  let δP := (δM).comp (Subgroup.inclusion (hPJ))
  have hdet : (δΓ).comp (Subgroup.inclusion (hPΓ)) = δP :=
    fineDeterminant_comp_fineParabolic φ hφ M hM hb hβ (L) hper h₀ (aₑ).basis
      (ϖ) (ν) hrM hsM qM S.chain hS rfl hSM (B) (hB) hMS
  have hξ := fineLayerRepresentation_comp_fineParabolic φ hφ M hM hb hβ S.chain hS hSM
    hper h₀ a hV hrM hsM qM hMS
  have hκ : (Langlands.twist (χ.comp (δM)) κ).comp (Subgroup.inclusion (hPJ)) =
      Langlands.twist (χ.comp δP) (κ.comp (Subgroup.inclusion (hPJ))) := rfl
  rw [hκ, ← hξ]
  exact nestedTwistedTensorHomEquiv (hPΓ) (hJΓ) (κ.comp (Subgroup.inclusion (hPJ))) σ
    e (ξΓ) π χ (δΓ) δP hdet

end Comparison

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  (π : Representation ℂ (Module.End F (Fin n → F))ˣ Y)

variable
  (hind : NestedBetaExtensionInductionStatement.{uF, uF, 0, 0, 0})
  (htransfer : NestedBetaExtensionTransferStatement.{uF, uF, 0, 0, 0, 0})
  (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
  (hnest : ∀ i : ℤ, ∃ j : ℤ, S.chain.lattice j = M.chain.lattice i)
  (θM : H₁[M,qM] →* ℂˣ) (hθM : θM ∈ simpleCharacters ψF M.chain M.n M.b qM.tail 0)
  (θS : H₁[S,qS] →* ℂˣ) (hθS : θS ∈ simpleCharacters ψF S.chain S.n S.b qS.tail 0)
  (hagree : characterAgreesOn (H₁[M,qM] ⊓ H₁[S,qS]) θM θS (fun _ => 1))
  {dηM dηS dκM : ℕ}
  (ηM : Representation ℂ J₁[M,qM] (Fin dηM → ℂ))
  (hηM : IsHeisenbergRepresentation M.chain M.n M.b qM.tail θM ηM)
  (ηS : Representation ℂ J₁[S,qS] (Fin dηS → ℂ))
  (hηS : IsHeisenbergRepresentation S.chain S.n S.b qS.tail θS ηS)
  (κM : Representation ℂ J[M,qM] (Fin dκM → ℂ))
  (hκM : IsBetaExtension M.chain M.n M.b qM.tail ηM κM)

local notation "hUJ" => (show U ≤ J[S,qS] by
  rw [← hbS]
  exact relativeUnitFiltration_le_simpleJ S.chain S.n S.b qS.tail)
local notation "iU" => (Subgroup.inclusion (hUJ)).comp (eU).toMonoidHom
local notation "ξS" => (ξΓ).comp (Subgroup.inclusion (hJΓ))
local notation "ξP" => (parabolicRep (D)).comp (redP)

include hMS hrS hsS hind htransfer ψF hψ hnest θM hθM θS hθS hagree hηM hηS hκM in
set_option maxHeartbeats 1600000 in
/-- A fine tensor intertwiner gives a parabolic intertwiner after twisting the chosen
maximal beta-extension by a residue determinant character. -/
theorem exists_parabolicIntertwiner_of_fine
    (hcompare : BetaExtensionDeterminantComparisonStatement.{uF, 0, 0, uE})
    (hδM : IsSimpleJResidueDeterminant M hsM qM (δM)) {dκ dξ : ℕ}
    (κ : Representation ℂ J[S,qS] (Fin dκ → ℂ))
    (hκ : IsBetaExtension S.chain S.n S.b qS.tail ηS κ)
    (ξ : Representation ℂ J[S,qS] (Fin dξ → ℂ))
    (hξ : ∀ j : J[S,qS], j.val ∈ J₁[S,qS] → ξ j = 1)
    (eξ : Representation.Equiv (ξ.comp (iU)) a.inflation)
    (f : (κ.tprod ξ).IntertwiningMap (π.comp J[S,qS].subtype)) (hf : f ≠ 0) :
    ∃ χ : 𝓀[E]ˣ →* ℂˣ,
      IsBetaExtension M.chain M.n M.b qM.tail ηM (Langlands.twist (χ.comp (δM)) κM) ∧
      ∃ f' : (tprod ((Langlands.twist (χ.comp (δM)) κM).comp (Subgroup.inclusion (hPJ)))
        (ξP)).IntertwiningMap (π.comp (P).subtype), f' ≠ 0 := by
  obtain ⟨σ, hσ, hcoind⟩ := exists_compatibleBetaExtension hind htransfer ψF hψ M S hbS
    hrM hrS hsM hsS hnest qM qS θM hθM θS hθS hagree ηM hηM ηS hηS κM hκM
  obtain ⟨e⟩ := hcoind (hPJ) (hPΓ) (hJΓ)
  have hδS := fineDeterminant_isResidueDeterminant φ hφ M S hM hb hβ hS hSM hMS hper h₀
    a hV hrM hsM qM hrS hsS qS hbS hδM
  obtain ⟨χ, ⟨eκ⟩⟩ :=
    (hcompare F n ψF hψ S hrS hsS qS _ (δS) hδS θS hθS _ ηS hηS _ σ hσ).1 _ κ hκ
  have hκM' :=
    (hcompare F n ψF hψ M hrM hsM qM _ (δM) hδM θM hθM _ ηM hηM _ κM hκM).2 χ
  let eξ' := fineLayerRepresentation_comp_simpleJEquiv φ hφ M hM hb hβ S.chain hS hSM hper h₀
    a hV S hrS hsS qS hbS rfl (hUJ) (hJΓ) ξ hξ eξ
  let eFine := intertwiningMapLinearCongr (FiniteTensorFiltration.tprodCongr eκ eξ')
    (Representation.Equiv.refl (π.comp J[S,qS].subtype))
  let eNested := nestedParabolicHomEquiv φ hφ M S hM hb hβ hS hSM hMS hper h₀
    a hV hrM hsM qM hrS hsS qS hbS κM σ π e χ
  let eHom := eFine.trans eNested.symm
  exact ⟨χ, hκM', eHom f, (LinearEquiv.map_ne_zero_iff eHom).mpr hf⟩

include hMS hrS hsS hind htransfer ψF hψ hnest θM hθM θS hθS hagree hηM hηS hκM in
set_option maxHeartbeats 2500000 in
/-- A parabolic intertwiner for a maximal beta-extension gives a fine tensor intertwiner
for a compatible beta-extension and a finite model of the fine Levi inflation. -/
theorem exists_fineIntertwiner_of_parabolic
    (f : (tprod (κM.comp (Subgroup.inclusion (hPJ))) (ξP)).IntertwiningMap
      (π.comp (P).subtype)) (hf : f ≠ 0) :
    ∃ (κ : Representation ℂ J[S,qS] (Fin dηS → ℂ)),
      IsBetaExtension S.chain S.n S.b qS.tail ηS κ ∧
      ∃ (dξ : ℕ) (ξ : Representation ℂ J[S,qS] (Fin dξ → ℂ)),
        IsSmoothRepresentation ξ ∧ (∀ j : J[S,qS], j.val ∈ J₁[S,qS] → ξ j = 1) ∧
        Nonempty (Representation.Equiv (ξ.comp (iU)) a.inflation) ∧
        ∃ f' : (κ.tprod ξ).IntertwiningMap (π.comp J[S,qS].subtype), f' ≠ 0 := by
  obtain ⟨κ, hκ, hcoind⟩ := exists_compatibleBetaExtension hind htransfer ψF hψ M S hbS
    hrM hrS hsM hsS hnest qM qS θM hθM θS hθS hagree ηM hηM ηS hηS κM hκM
  obtain ⟨e⟩ := hcoind (hPJ) (hPΓ) (hJΓ)
  have eNested := nestedParabolicHomEquiv φ hφ M S hM hb hβ hS hSM hMS hper h₀
    a hV hrM hsM qM hrS hsS qS hbS κM κ π e 1
  simp only [MonoidHom.one_comp] at eNested
  rw [Langlands.twist_one, Langlands.twist_one] at eNested
  let ξ := (FiniteRep.ofRepresentation (ξS)).ρ
  let eModel := FiniteRep.modelEquiv (ξS)
  let eFine := intertwiningMapLinearCongr
    (FiniteTensorFiltration.tprodCongr (Representation.Equiv.refl κ) eModel)
    (Representation.Equiv.refl (π.comp J[S,qS].subtype))
  let eHom := eNested.trans eFine
  have hξ (j : J[S,qS]) (hj : j.val ∈ S.chain.unitFiltration 1) : ξ j = 1 := by
    have htriv : (ξS) j = 1 := fineLayerRepresentation_apply_congruence φ hφ M hM hb hβ
      S.chain hS hSM hper h₀ a hV (Subgroup.inclusion (hJΓ) j) hj
    exact finiteModel_apply_eq_one (ξS) j htriv
  let eLayer := fineLayerRepresentationEquiv φ hφ M hM hb hβ S.chain hS hSM hper h₀ a hV
  let eξ := (FiniteTensorFiltration.compCongr eModel.symm (iU)).trans eLayer.symm
  exact ⟨κ, hκ, _, ξ, ⟨S.chain, 1, hξ⟩,
    fun j hj => hξ j (simpleJGroup_le_unitFiltration S.chain S.n S.b qS.tail 1 hj),
    ⟨eξ⟩, eHom f, (LinearEquiv.map_ne_zero_iff eHom).mpr hf⟩

end Nested

end Langlands.BushnellKutzko.SplitTypeJacquet
