import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerLayerData
import Langlands.BushnellKutzko.SplitTypeJacquet.LayerTransport
import Langlands.BushnellKutzko.SplitTypeJacquet.FiniteMackey
import Langlands.Representation.Clifford.IrreduciblePullback
import Langlands.Weil.Representation.IsomorphismInvarianceProof

/-! # Standard coordinates for the centralizer chain of a split type

For cuspidal layer data `a` on the chain `L_E` of the centralizer order over `𝔬_E`, transported
to the chain over `𝒪[E]` and written in a basis adapted to that chain, the unit group of a
standard order maps into `U(𝔅)` (`centralizerToAut_mem`), and the inflation of the layer factors
is the standard type of a finite cuspidal datum over the residue field of `E`
(`centralizerTensorEquiv_inflation`). If the factor classes of the layers before a cut `j` differ
from those from `j` on, the corresponding block labels of the datum are separated
(`blockLabel_ne_of_separated`). -/

noncomputable section

open ValuativeRel IsLocalRing Langlands.GeneralLinear Langlands.FiniteGeneralLinear

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uE uV

section ClassTransport

variable {k k' : Type*} [Field k] [Field k'] (ψ : k ≃+* k')

/-- If the composites of two cuspidal representations with the inverse of a field isomorphism
have the same label, the representations have the same factor class. -/
theorem factorClass_eq_of_label_comp_eq [Finite k'] {r r' d d' : ℕ} (hr : 0 < r) (hr' : 0 < r')
    (f : Representation ℂ (GeneralLinear r k) (Fin d → ℂ))
    (f' : Representation ℂ (GeneralLinear r' k) (Fin d' → ℂ))
    (hf : f.IsIrreducible ∧ IsCuspidal f) (hf' : f'.IsIrreducible ∧ IsCuspidal f')
    (hg : Representation.IsIrreducible (f.comp (glMap ψ.symm)) ∧
      IsCuspidal (f.comp (glMap ψ.symm)))
    (hg' : Representation.IsIrreducible (f'.comp (glMap ψ.symm)) ∧
      IsCuspidal (f'.comp (glMap ψ.symm)))
    (h : (⟨⟨r, hr⟩, CuspidalModelClass.ofRepresentation (f.comp (glMap ψ.symm)) hg.1 hg.2⟩ :
        PositiveCuspidalLabel k') =
      ⟨⟨r', hr'⟩, CuspidalModelClass.ofRepresentation (f'.comp (glMap ψ.symm)) hg'.1 hg'.2⟩) :
    (⟨r, (CuspidalRep.of f hf.1 hf.2).isoClass⟩ : Σ n : ℕ, CuspidalClass n k) =
      ⟨r', (CuspidalRep.of f' hf'.1 hf'.2).isoClass⟩ := by
  have hrr : r = r' := congrArg (fun x : PositiveCuspidalLabel k' => x.1.val) h
  subst hrr
  have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  obtain ⟨e⟩ := (CuspidalModelClass.ofRepresentation_eq_iff _ _ hg.1 hg'.1 hg.2 hg'.2).mp h'
  have hint : ∀ x : GeneralLinear r k,
      e.toLinearEquiv.toLinearMap ∘ₗ f x = f' x ∘ₗ e.toLinearEquiv.toLinearMap := by
    intro x
    have h1 := e.isIntertwining' (glMap ψ x)
    have h2 : (f.comp (glMap ψ.symm)) (glMap ψ x) = f x := by
      rw [MonoidHom.comp_apply, glMap_symm_glMap]
    have h2' : (f'.comp (glMap ψ.symm)) (glMap ψ x) = f' x := by
      rw [MonoidHom.comp_apply, glMap_symm_glMap]
    rw [h2, h2'] at h1
    exact h1
  rw [(CuspidalRep.isoClass_eq_iff (CuspidalRep.of f hf.1 hf.2)
    (CuspidalRep.of f' hf'.1 hf'.2)).mpr ⟨Representation.Equiv.mk e.toLinearEquiv hint⟩]

end ClassTransport

section Coordinates

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
  (𝓛 : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  (a : (𝓛.subfieldChain E hE).CuspidalLayerData) {m : ℕ} (hV : Module.finrank E V = m + 1)

local notation "L_E" => 𝓛.subfieldChain E hE
local notation "C" => centralizerChain φ hφ 𝓛 hE
local notation "a'" => transportLayerData φ hφ 𝓛 hE a

/-- Invertible matrices over `E` acting on `V` through the basis adapted to the centralizer
chain and to the transported layer bases. -/
def centralizerToAut : GL (Fin (m + 1)) E ≃* (Module.End E V)ˣ :=
  stdToAut (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a'))

theorem centralizerToAut_mem (x : J0 E (blkOf (layerShapeV hV (a')))) :
    centralizerToAut φ hφ 𝓛 hE a hV x ∈ (L_E).unitFiltration 0 := by
  rw [← centralizerChain_unitFiltration φ hφ 𝓛 hE]
  exact stdToAut_layer_memV hV (a') x

/-- The tensor product of the layer factors identified with the Levi tensor of the finite datum
of the transported layer data. -/
def centralizerTensorEquiv :
    PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ) ≃ₗ[ℂ] (layerDatumV hV (a')).leviRep :=
  (layerTensorTransport φ hφ 𝓛 hE a).trans (layerTensorEquivV hV (a'))

/-- **The inflation of the layer factors is the standard type.** On the unit group of the
standard order, written through `centralizerToAut`, the inflation of the cuspidal layer factors to
`U(𝔅)` is the standard type of the finite datum `layerDatumV hV a'`. -/
theorem centralizerTensorEquiv_inflation (x : J0 E (blkOf (layerShapeV hV (a'))))
    (w : PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ)) :
    centralizerTensorEquiv φ hφ 𝓛 hE a hV
        (a.inflation ⟨_, centralizerToAut_mem φ hφ 𝓛 hE a hV x⟩ w) =
      stdType (layerDatumV hV (a')) x (centralizerTensorEquiv φ hφ 𝓛 hE a hV w) := by
  change layerTensorEquivV hV (a') (layerTensorTransport φ hφ 𝓛 hE a (a.inflation _ w)) = _
  rw [layerTensorTransport_inflation]
  exact layerTensorEquiv_inflationV hV (a') x _

include φ hφ hV in
/-- The inflation of the tensor of irreducible layer factors to the centralizer order is
irreducible. Reduction of the standard order's unit group onto the finite parabolic is surjective. -/
theorem isIrreducible_inflation : Representation.IsIrreducible a.inflation := by
  let D := layerDatumV hV (a')
  have hred : Function.Surjective (redJ0 (F := E) D.shape) := by
    intro p
    obtain ⟨g, hg⟩ := IntegralReduction.reduction_surjective (valuation E).integer m p.val
    let x : J0 E (blkOf D.shape) :=
      ⟨g.val, (red_mem_parabolic_iff g).mp (hg ▸ p.property)⟩
    exact ⟨x, Subtype.ext hg⟩
  have hstd : Representation.IsIrreducible (stdType D) :=
    (OrderIso.isSimpleOrder_iff (subrepCompOrderIso (parabolicRep D) (redJ0 (F := E) D.shape) hred)).mpr
      (isIrreducible_parabolicRep D)
  let c : J0 E (blkOf D.shape) →* (L_E).unitFiltration 0 :=
    ((centralizerToAut φ hφ 𝓛 hE a hV).toMonoidHom.comp (J0 E (blkOf D.shape)).subtype)
      |>.codRestrict _ (centralizerToAut_mem φ hφ 𝓛 hE a hV)
  let e : Representation.Equiv (a.inflation.comp c) (stdType D) :=
    Representation.Equiv.mk (centralizerTensorEquiv φ hφ 𝓛 hE a hV)
      (fun x => LinearMap.ext (centralizerTensorEquiv_inflation φ hφ 𝓛 hE a hV x))
  exact Langlands.FiniteRepresentation.SplitDegree.isIrreducible_of_comp a.inflation c
    ((Langlands.Weil.IsomorphismInvariance.irreducible_iff e).mpr hstd)

/-- **Separated labels.** If the factor classes on the layers before `j` differ from those on the
layers from `j` on, then in the reversed block order of `layerDatumV hV a'` the labels of the first
`e - j` blocks differ from those of the remaining blocks, where `e` is the period. -/
theorem blockLabel_ne_of_separated {j : ℕ}
    (hsep : ∀ i i' : Fin (L_E).period, (i : ℕ) < j → j ≤ (i' : ℕ) →
      a.factorClass i ≠ a.factorClass i')
    (b b' : Fin (layerShapeV hV (a')).length) (hb : (b : ℕ) < (C).period - j)
    (hb' : (C).period - j ≤ (b' : ℕ)) :
    (layerDatumV hV (a')).blockLabel b ≠ (layerDatumV hV (a')).blockLabel b' := by
  intro hlab
  have hp := centralizerChain_period φ hφ 𝓛 hE
  have h := factorClass_eq_of_label_comp_eq (residueEquivE φ) _ _
    (a.factor (Fin.cast hp (Fin.revPerm b))) (a.factor (Fin.cast hp (Fin.revPerm b')))
    (a.cuspidal _) (a.cuspidal _) ((a').cuspidal _) ((a').cuspidal _) hlab
  have hrev : ∀ c : Fin (C).period,
      ((Fin.cast hp (Fin.revPerm c) : Fin (L_E).period) : ℕ) = (C).period - (c + 1) := by
    intro c
    rw [Fin.val_cast, Fin.revPerm_apply, Fin.val_rev]
  have hlt : ∀ c : Fin (layerShapeV hV (a')).length, (c : ℕ) < (C).period := fun c => c.isLt
  have hb1 : j ≤ ((Fin.cast hp (Fin.revPerm b) : Fin (L_E).period) : ℕ) := by
    rw [hrev b]
    have := hlt b
    omega
  have hb2 : ((Fin.cast hp (Fin.revPerm b') : Fin (L_E).period) : ℕ) < j := by
    rw [hrev b']
    have := hlt b'
    omega
  exact hsep _ _ hb2 hb1 h.symm

end Coordinates

end Langlands.BushnellKutzko.SplitTypeJacquet
