import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerChain
import Langlands.BushnellKutzko.SplitTypeJacquet.FieldTransport
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardType

/-! # Cuspidal layer data on the centralizer chain over the valuation ring of `E`

Cuspidal layer data `a` for the chain `L_E` over `𝔬_E` transport to cuspidal layer data
`transportLayerData a` for the same chain over `𝒪[E]`: the layer bases are transported and each
factor is composed with the entrywise inverse of the residue field isomorphism. After reindexing
the tensor product by the period of the transferred chain (`layerTensorTransport`), the inflation
of `a` to `U(𝔅)` coincides with the inflation of the transported data
(`layerTensorTransport_inflation`). -/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

variable [ValuativeRel E] [IsDiscreteValuationRing (subfieldIntegers F E)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)

variable (𝓛 : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)

local notation "L_E" => 𝓛.subfieldChain E hE
local notation "C" => centralizerChain φ hφ 𝓛 hE

/-- The cuspidal layer data transported to the chain over the valuation ring of `E`: the same
ranks, dimensions and factors, with the layer bases transported and the factors composed with the
inverse of the residue field isomorphism. -/
def transportLayerData (a : (L_E).CuspidalLayerData) : (C).CuspidalLayerData where
  rank i := a.rank (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i)
  dim i := a.dim (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i)
  basis i := transportBasis φ hφ 𝓛 hE _ (a.basis (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i))
  factor i := (a.factor (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i)).comp
    (glMap (residueEquivE φ).symm)
  cuspidal i := by
    constructor
    · refine (OrderIso.isSimpleOrder_iff (subrepCompOrderIso _ _ ?_)).mpr (a.cuspidal _).1
      intro g
      exact ⟨glMap (residueEquivE φ) g, glMap_symm_glMap (residueEquivE φ) g⟩
    · exact isCuspidal_comp_glMap (residueEquivE φ) (a.cuspidal
        (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i)).2

/-- The layer reduction of the transported data, mapped back to the residue field of the
integral closure, is the original layer reduction. -/
theorem glMap_layerReduction_transport (a : (L_E).CuspidalLayerData)
    (g : (L_E).unitFiltration 0) (i : Fin (C).period) :
    glMap (residueEquivE φ).symm ((C).layerReduction (transportLayerData φ hφ 𝓛 hE a).basis
        ⟨g, by rw [centralizerChain_unitFiltration]; exact g.2⟩ i) =
      (L_E).layerReduction a.basis g (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i) := by
  ext r s
  rw [glMap_apply]
  have h := layerReduction_transfer φ hφ 𝓛 hE a.basis g i r s
  exact (congrArg (residueEquivE φ).symm h).trans (RingEquiv.symm_apply_apply _ _)

/-- The tensor product of the layer factors, reindexed by the period of the transferred chain. -/
def layerTensorTransport (a : (L_E).CuspidalLayerData) :
    PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => Fin ((transportLayerData φ hφ 𝓛 hE a).dim i) → ℂ) :=
  PiTensorProduct.reindex ℂ (fun i => Fin (a.dim i) → ℂ)
    (finCongr (centralizerChain_period φ hφ 𝓛 hE).symm)

theorem layerTensorTransport_tprod (a : (L_E).CuspidalLayerData) (v : ∀ i, Fin (a.dim i) → ℂ) :
    layerTensorTransport φ hφ 𝓛 hE a (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => v (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i)) :=
  PiTensorProduct.reindex_tprod _ _

/-- **The inflation is unchanged by the transfer.** -/
theorem layerTensorTransport_inflation (a : (L_E).CuspidalLayerData)
    (g : (L_E).unitFiltration 0) (w : PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ)) :
    layerTensorTransport φ hφ 𝓛 hE a (a.inflation g w) =
      (transportLayerData φ hφ 𝓛 hE a).inflation
        ⟨g, by rw [centralizerChain_unitFiltration]; exact g.2⟩
        (layerTensorTransport φ hφ 𝓛 hE a w) := by
  have key : (layerTensorTransport φ hφ 𝓛 hE a).toLinearMap ∘ₗ a.inflation g =
      (transportLayerData φ hφ 𝓛 hE a).inflation
        ⟨g, by rw [centralizerChain_unitFiltration]; exact g.2⟩ ∘ₗ
        (layerTensorTransport φ hφ 𝓛 hE a).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine ((congrArg (layerTensorTransport φ hφ 𝓛 hE a)
      (PiTensorProduct.map_tprod _ _)).trans (layerTensorTransport_tprod φ hφ 𝓛 hE a _)).trans ?_
    refine Eq.trans ?_ (congrArg ((transportLayerData φ hφ 𝓛 hE a).inflation
      ⟨g, by rw [centralizerChain_unitFiltration]; exact g.2⟩)
      (layerTensorTransport_tprod φ hφ 𝓛 hE a v)).symm
    refine Eq.trans ?_ (PiTensorProduct.map_tprod _ _).symm
    congr 1
    funext i
    exact (congrArg (fun M => a.factor (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i) M
      (v (Fin.cast (centralizerChain_period φ hφ 𝓛 hE) i)))
      (glMap_layerReduction_transport φ hφ 𝓛 hE a g i)).symm
  exact LinearMap.congr_fun key w

end Langlands.BushnellKutzko.SplitTypeJacquet
