import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerCoordinates
import Langlands.BushnellKutzko.SplitTypeJacquet.FineParabolicQuotient

/-! # Inflation of the finite Levi type to the fine congruence product -/

noncomputable section

open Representation ValuativeRel Langlands.GeneralLinear Langlands.FiniteGeneralLinear
open scoped Pointwise

namespace Langlands.BushnellKutzko.SplitTypeJacquet

set_option quotPrecheck false

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  [FiniteDimensional F E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ x, algebraMap 𝒪[E] E (φ x) = algebraMap _ E x)
  (M : Stratum 𝒪[F] F V) (hM : ∀ t : Eˣ, subfieldUnits F E V t ∈ M.chain.stabilizer)
  {β : E} (hb : subfieldEmbedding F E V β = M.b)
  (hβ : Algebra.adjoin F ({β} : Set E) = ⊤)
  (A : LatticeChain 𝒪[F] F V) (hA : ∀ t : Eˣ, subfieldUnits F E V t ∈ A.stabilizer)
  (hAM : A.unitFiltration 0 ≤ M.chain.unitFiltration 0)

local notation "C" => centralizerChain (F := F) (E := E) (V := V) φ hφ M.chain hM
local notation "L" => centralizerChain (F := F) (E := E) (V := V) φ hφ A hA
local notation "Lₑ" => A.subfieldChain E hA

variable (hper : (centralizerChain φ hφ M.chain hM).period = 1)
  (h₀ : (centralizerChain φ hφ M.chain hM).lattice 0 = (centralizerChain φ hφ A hA).lattice 0)
  (a : (LatticeChain.subfieldChain A E hA).CuspidalLayerData)
  {m : ℕ} (hV : Module.finrank E V = m + 1)

local notation "aₑ" => transportLayerData φ hφ A hA a
local notation "D" => layerDatumV hV (aₑ)
local notation "B" => layerShapeV hV (aₑ)
local notation "uB" => relativeUnitFiltration A M.b 0
local notation "Γ" => (uB ⊔ A.unitFiltration 1 : Subgroup (Module.End F V)ˣ)
local notation "eB" => (A.relativeUnitFiltrationEquiv hA hβ 0).trans
  (MulEquiv.subgroupCongr (show relativeUnitFiltration A (subfieldEmbedding F E V β) 0 = uB by
    rw [hb]))
local notation "redL" => fineLeviReduction (F := F) (E := E) (V := V) (β := β)
  φ hφ M hM hb hβ A hA (L) rfl hAM hper h₀
  (aₑ).basis (unif_irreducible (F := E)) (layerEquivV hV (aₑ)) (B)
  (layerEquiv_lt_iffV hV (aₑ))

/-- The Levi tensor inflated to the product of the fine relative units with the first
ambient congruence subgroup. -/
def fineLayerRepresentation : Representation ℂ Γ (D).leviRep :=
  (D).leviRep.ρ.comp (redL)

local notation "ξΓ" => fineLayerRepresentation φ hφ M hM hb hβ A hA hAM hper h₀ a hV
local notation "incB" => Subgroup.inclusion (show uB ≤ Γ from le_sup_left)

theorem fineLayerRepresentation_apply_congruence (g : Γ) (hg : g.val ∈ A.unitFiltration 1) :
    (ξΓ) g = 1 := by
  have h := fineLeviReduction_apply_congruence φ hφ M hM hb hβ A hA (L) rfl hAM hper h₀
    (aₑ).basis (unif_irreducible (F := E)) (layerEquivV hV (aₑ)) (B)
    (layerEquiv_lt_iffV hV (aₑ)) ⟨g.val, hg⟩
  exact (congrArg (D).leviRep.ρ h).trans (map_one (D).leviRep.ρ)

/-- On the fine relative order's units the inflated Levi tensor is equivalent to the
original tensor of layer factors. -/
def fineLayerRepresentationEquiv :
    Representation.Equiv (a.inflation)
      ((ξΓ).comp ((incB).comp (eB).toMonoidHom)) := by
  refine Representation.Equiv.mk (centralizerTensorEquiv φ hφ A hA a hV) fun u => ?_
  let b : uB := (eB) u
  let eU := centralizerUnitEquiv φ hφ M.chain hM hb hβ 0
  let inBU := Subgroup.inclusion (fineRelativeUnits_le_maximal M A hAM)
  let g := eU.symm (inBU b)
  have hb' : b.val = relativeEndUnits E u.val := rfl
  have hg : g.val = u.val := by
    apply Units.ext
    apply LinearMap.restrictScalars_injective F
    have he := congrArg Subtype.val (eU.apply_symm_apply (inBU b))
    rw [coe_centralizerUnitEquiv] at he
    exact congrArg Units.val (he.trans hb')
  let y := maximalUnitCoordinates (L) (C) hper h₀ (aₑ).basis
    (unif_irreducible (F := E)) (layerEquivV hV (aₑ)) g
  have hy : (y : GL (Fin (m + 1)) E) ∈ J0 E (blkOf (D).shape) := by
    apply (stdToAut_mem_unitFiltration_zero_iff (L) (aₑ).basis (unif_irreducible (F := E))
      (layerEquivV hV (aₑ)) (layerEquiv_lt_iffV hV (aₑ)) y.val).mp
    rw [coe_maximalUnitCoordinates, MulEquiv.apply_symm_apply, hg, centralizerChain_unitFiltration]
    exact u.property
  let x : J0 E (blkOf (D).shape) := ⟨y.val, hy⟩
  have hx : (⟨_, centralizerToAut_mem φ hφ A hA a hV x⟩ : (Lₑ).unitFiltration 0) = u := by
    apply Subtype.ext
    change stdToAut (L) (aₑ).basis (unif_irreducible (F := E)) (layerEquivV hV (aₑ)) y.val = u.val
    rw [coe_maximalUnitCoordinates, MulEquiv.apply_symm_apply, hg]
  apply LinearMap.ext
  intro w
  have h := centralizerTensorEquiv_inflation φ hφ A hA a hV x w
  rw [hx] at h
  have hred := fineLeviReduction_apply_fineUnits φ hφ M hM hb hβ A hA (L) rfl hAM hper h₀
    (aₑ).basis (unif_irreducible (F := E)) (layerEquivV hV (aₑ)) (B)
    (layerEquiv_lt_iffV hV (aₑ)) b
  exact h.trans (congrArg (fun t => (D).leviRep.ρ t (centralizerTensorEquiv φ hφ A hA a hV w))
    hred.symm)

section FineJ

variable (S : Stratum 𝒪[F] F V) (hrS : S.r = 0) (hsS : S.IsSimple)
  (qS : S.DefiningSequenceChoice) (hbS : S.b = M.b)

local notation "J" => simpleJ S.chain S.n S.b qS.tail
local notation "J¹" => simpleJGroup S.chain S.n S.b qS.tail 1

include hrS hsS hbS in
theorem fineSimpleJ_le_fineProduct :
    J ≤ relativeUnitFiltration S.chain M.b 0 ⊔ S.chain.unitFiltration 1 := by
  rw [← hbS, simpleJ_eq_sup S hrS hsS qS]
  exact sup_le_sup_left (simpleJGroup_le_unitFiltration S.chain S.n S.b qS.tail 1) _

include hrS hsS hbS in
/-- A representation of the fine `J` group is the restriction of the inflated Levi type
if it is trivial on the first `J` group and has the given layer inflation on the relative units. -/
def fineLayerRepresentation_comp_simpleJEquiv
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hA' : A = S.chain) (hBJ : uB ≤ J) (hJΓ : J ≤ Γ)
    (ξ : Representation ℂ J W) (hξ : ∀ j : J, j.val ∈ J¹ → ξ j = 1)
    (eξ : Representation.Equiv (ξ.comp ((Subgroup.inclusion hBJ).comp (eB).toMonoidHom))
      a.inflation) :
    Representation.Equiv ξ ((ξΓ).comp (Subgroup.inclusion hJΓ)) := by
  let e := eξ.trans (fineLayerRepresentationEquiv φ hφ M hM hb hβ A hA hAM hper h₀ a hV)
  refine Representation.Equiv.mk e.toLinearEquiv fun j => ?_
  have hj : j.val ∈ (uB ⊔ J¹ : Subgroup (Module.End F V)ˣ) := by
    rw [hA', ← hbS, ← simpleJ_eq_sup S hrS hsS qS]
    exact j.property
  have hn : uB ≤ Subgroup.normalizer (J¹ : Set (Module.End F V)ˣ) := by
    rw [hA', ← hbS]
    exact relativeUnits_le_normalizer_simpleJOne S hrS hsS qS
  change j.val ∈ ((uB ⊔ J¹ : Subgroup (Module.End F V)ˣ) : Set (Module.End F V)ˣ) at hj
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn] at hj
  obtain ⟨b, hbU, u, hu, hj⟩ := hj
  let b' : uB := ⟨b, hbU⟩
  let u' : J := ⟨u, simpleJGroup_one_le_simpleJ S.chain S.n S.b qS.tail hu⟩
  let jB := Subgroup.inclusion hBJ b'
  have hj' : j = jB * u' := Subtype.ext hj.symm
  have hu' : u ∈ A.unitFiltration 1 := hA'.symm ▸
    simpleJGroup_le_unitFiltration S.chain S.n S.b qS.tail 1 hu
  have hΓ := fineLayerRepresentation_apply_congruence φ hφ M hM hb hβ A hA hAM hper h₀ a hV
    (Subgroup.inclusion hJΓ u') hu'
  rw [hj', map_mul, hξ u' hu, mul_one, map_mul]
  change _ = ((ξΓ) ((incB) b') * (ξΓ) (Subgroup.inclusion hJΓ u')) ∘ₗ
    (e.toLinearEquiv : W →ₗ[ℂ] (D).leviRep)
  rw [hΓ, mul_one]
  obtain ⟨v, hv⟩ := (eB).surjective b'
  have he := e.isIntertwining' v
  change (e.toLinearEquiv : W →ₗ[ℂ] (D).leviRep) ∘ₗ ξ (Subgroup.inclusion hBJ ((eB) v)) =
    (ξΓ) ((incB) ((eB) v)) ∘ₗ (e.toLinearEquiv : W →ₗ[ℂ] (D).leviRep) at he
  rw [hv] at he
  exact he

end FineJ

variable (hr : M.r = 0) (hs : M.IsSimple) (q : M.DefiningSequenceChoice)

local notation "J₁" => simpleJGroup M.chain M.n M.b q.tail 1
local notation "P" => (uB ⊔ J₁ : Subgroup (Module.End F V)ˣ)

/-- On the inverse image of the finite parabolic the inflated Levi tensor is the
pullback of the parabolic representation. -/
theorem fineLayerRepresentation_comp_fineParabolic (hMA : M.chain.unitFiltration 1 ≤ A.unitFiltration 1) :
    (ξΓ).comp (Subgroup.inclusion (fineParabolic_le_fineProduct M A q hMA) : P →* Γ) =
      (parabolicRep (D)).comp
        (fineParabolicReduction φ hφ M hM hb hβ A hA (L) rfl hAM hper h₀
          (aₑ).basis (unif_irreducible (F := E)) (layerEquivV hV (aₑ)) (B)
          (layerEquiv_lt_iffV hV (aₑ)) hr hs q) := by
  change (D).leviRep.ρ.comp ((redL).comp _) = (D).leviRep.ρ.comp (((D).shape.leviProjection _).comp _)
  exact congrArg ((D).leviRep.ρ.comp)
    (fineLeviReduction_comp_fineParabolic φ hφ M hM hb hβ A hA (L) rfl hAM hper h₀
      (aₑ).basis (unif_irreducible (F := E)) (layerEquivV hV (aₑ)) (B)
      (layerEquiv_lt_iffV hV (aₑ)) hr hs q hMA)

end Langlands.BushnellKutzko.SplitTypeJacquet
