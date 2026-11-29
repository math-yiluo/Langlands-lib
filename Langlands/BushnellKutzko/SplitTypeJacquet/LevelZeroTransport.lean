import Langlands.BushnellKutzko.SplitTypeJacquet.LayerTransport

/-! # Standard coordinates for a lattice chain with cuspidal layer data

For a lattice chain `L` in `F^{m+1}` with cuspidal layer data `a`, the block shape `layerShape a`
lists the layer ranks in reversed order. Reversing makes the order `𝔄(L)` block upper
triangular modulo the maximal ideal. The matrix `layerChange a` takes the standard basis to the
adapted basis, so conjugation by it carries the unit group `J0 F (blkOf (layerShape a))` of the
standard order onto the matrices of `U(𝔄)`. -/

open ValuativeRel Matrix Langlands.GeneralLinear Langlands.Geometric

noncomputable section

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable {m : ℕ} {L : LatticeChain 𝒪[F] F (Fin (m + 1) → F)}

local notation "finrankCoordinates" =>
  (Module.finrank_fin_fun F (n := m + 1))

theorem layerRank_pos (a : L.CuspidalLayerData) (i : Fin L.period) :
    0 < a.rank i :=
  layerRank_posV a i

theorem layerRank_sum (a : L.CuspidalLayerData) :
    ∑ i, a.rank (Fin.revPerm i) = m + 1 :=
  layerRank_sumV finrankCoordinates a

/-- The block shape with the layer ranks of `a` in reversed order. -/
def layerShape (a : L.CuspidalLayerData) : BlockShape (m + 1) :=
  layerShapeV finrankCoordinates a

/-- Standard coordinates numbered by the layers, the blocks being the layers in reversed
order. -/
def layerEquiv (a : L.CuspidalLayerData) :
    Fin (m + 1) ≃ Σ i : Fin L.period, Fin (a.rank i) :=
  layerEquivV finrankCoordinates a

theorem layerEquiv_fst (a : L.CuspidalLayerData) (c : Fin (m + 1)) :
    (layerEquiv a c).1 = Fin.revPerm (blockIndex (layerShape a) c) :=
  layerEquiv_fstV finrankCoordinates a c

theorem layerEquiv_symm_apply (a : L.CuspidalLayerData) (i : Fin L.period)
    (r : Fin (a.rank (Fin.revPerm i))) :
    (layerEquiv a).symm ⟨Fin.revPerm i, r⟩ = (layerShape a).index i r :=
  layerEquiv_symm_applyV finrankCoordinates a i r

theorem layerEquiv_lt_iff (a : L.CuspidalLayerData) (c c' : Fin (m + 1)) :
    ((layerEquiv a c).1 : ℕ) < ((layerEquiv a c').1 : ℕ) ↔
      blkOf (layerShape a) c' < blkOf (layerShape a) c :=
  layerEquiv_lt_iffV finrankCoordinates a c c'

/-- The adapted basis of `a`, numbered by the standard coordinates. -/
def layerBasis (a : L.CuspidalLayerData) : Module.Basis (Fin (m + 1)) F (Fin (m + 1) → F) :=
  coordBasis L a.basis (unif_irreducible (F := F)) (layerEquiv a)

/-- The matrix whose columns are the vectors of the adapted basis. -/
def layerChange (a : L.CuspidalLayerData) : GL (Fin (m + 1)) F :=
  ⟨(Pi.basisFun F (Fin (m + 1))).toMatrix (layerBasis a),
    (layerBasis a).toMatrix (Pi.basisFun F (Fin (m + 1))),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩

/-- Conjugation by `layerChange a` realises the action through the adapted basis. -/
theorem toLin_layerChange_conj (a : L.CuspidalLayerData) (x : GL (Fin (m + 1)) F) :
    Matrix.GeneralLinearGroup.toLin (layerChange a * x * (layerChange a)⁻¹) =
      stdToAut L a.basis (unif_irreducible (F := F)) (layerEquiv a) x := by
  apply Units.ext
  change Matrix.toLin' ((Pi.basisFun F (Fin (m + 1))).toMatrix (layerBasis a) *
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      (layerBasis a).toMatrix (Pi.basisFun F (Fin (m + 1)))) = _
  rw [coe_stdToAut]
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    (Pi.basisFun F (Fin (m + 1))) (layerBasis a) (Pi.basisFun F (Fin (m + 1))) (layerBasis a)
    (Matrix.toLin (layerBasis a) (layerBasis a) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F))
  rw [LinearMap.toMatrix_toLin, LinearMap.toMatrix_eq_toMatrix'] at h
  rw [h, Matrix.toLin'_toMatrix']
  rfl

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
/-- An irreducible cuspidal layer factor is equivalent to the chosen representative of its
class. -/
def factorEquiv (a : L.CuspidalLayerData) (i : Fin L.period) :
    Representation.Equiv (a.factor i)
      (VirtualCharacter.rep (CuspidalModelClass.ofRepresentation (a.factor i)
        (a.cuspidal i).1 (a.cuspidal i).2).val).ρ :=
  factorEquivV a i

open Langlands.FiniteGeneralLinear in
/-- The finite cuspidal datum of the layer factors, in reversed order. -/
def layerDatum (a : L.CuspidalLayerData) : HarishChandraDatum (m + 1) 𝓀[F] :=
  layerDatumV finrankCoordinates a

/-- Two different layer classes give two different block labels. -/
theorem exists_blockLabel_ne (a : L.CuspidalLayerData)
    (h : ∃ i j, a.factorClass i ≠ a.factorClass j) :
    ∃ i j, (layerDatum a).blockLabel i ≠ (layerDatum a).blockLabel j :=
  exists_blockLabel_neV finrankCoordinates a h

/-- The tensor product of the layer factors, reindexed in reversed order. -/
def layerTensorReindex (a : L.CuspidalLayerData) :
    PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => Fin (a.dim (Fin.revPerm i)) → ℂ) :=
  layerTensorReindexV a

theorem layerTensorReindex_tprod (a : L.CuspidalLayerData) (v : ∀ i, Fin (a.dim i) → ℂ) :
    layerTensorReindex a (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => v (Fin.revPerm i)) :=
  layerTensorReindex_tprodV a v

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
/-- The reindexed tensor product transported to the chosen class representatives. -/
def layerTensorCongr (a : L.CuspidalLayerData) :
    PiTensorProduct ℂ (fun i => Fin (a.dim (Fin.revPerm i)) → ℂ) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => (VirtualCharacter.rep ((layerDatum a).label i).val)) :=
  layerTensorCongrV finrankCoordinates a

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
theorem layerTensorCongr_tprod (a : L.CuspidalLayerData)
    (v : ∀ i, Fin (a.dim (Fin.revPerm i)) → ℂ) :
    layerTensorCongr a (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => (factorEquiv a (Fin.revPerm i)).toLinearEquiv (v i)) :=
  layerTensorCongr_tprodV finrankCoordinates a v

/-- The tensor product of the layer factors identified with the Levi tensor of the datum. -/
def layerTensorEquiv (a : L.CuspidalLayerData) :
    PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ) ≃ₗ[ℂ] (layerDatum a).leviRep :=
  layerTensorEquivV finrankCoordinates a

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
theorem layerTensorEquiv_tprod (a : L.CuspidalLayerData) (v : ∀ i, Fin (a.dim i) → ℂ) :
    layerTensorEquiv a (PiTensorProduct.tprod ℂ v) =
      (PiTensorProduct.tprod ℂ (fun i => (factorEquiv a (Fin.revPerm i)).toLinearEquiv
        (v (Fin.revPerm i))) :
          PiTensorProduct ℂ (fun i => (VirtualCharacter.rep ((layerDatum a).label i).val))) :=
  layerTensorEquiv_tprodV finrankCoordinates a v

theorem stdToAut_layer_mem (a : L.CuspidalLayerData) (x : J0 F (blkOf (layerShape a))) :
    stdToAut L a.basis (unif_irreducible (F := F)) (layerEquiv a) x ∈ L.unitFiltration 0 :=
  stdToAut_layer_memV finrankCoordinates a x

/-- On the layers, the reduction of the adapted action is the Levi part of the reduction of
the matrix. -/
theorem layerReduction_eq_leviProjection (a : L.CuspidalLayerData)
    (x : J0 F (blkOf (layerShape a))) (i : Fin L.period) :
    L.layerReduction a.basis ⟨_, stdToAut_layer_mem a x⟩ (Fin.revPerm i) =
      (layerShape a).leviProjection 𝓀[F] (redJ0 (layerShape a) x) i :=
  layerReduction_eq_leviProjectionV finrankCoordinates a x i

theorem inflation_tprod (a : L.CuspidalLayerData) (g : L.unitFiltration 0)
    (v : ∀ i, Fin (a.dim i) → ℂ) :
    a.inflation g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => a.factor i (L.layerReduction a.basis g i) (v i)) :=
  inflation_tprodV a g v

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
theorem stdType_layer_tprod (a : L.CuspidalLayerData) (x : J0 F (blkOf (layerShape a)))
    (w : ∀ i, (VirtualCharacter.rep ((layerDatum a).label i).val)) :
    stdType (layerDatum a) x (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (fun i => (VirtualCharacter.rep ((layerDatum a).label i).val).ρ
        ((layerShape a).leviProjection 𝓀[F] (redJ0 (layerShape a) x) i) (w i)) :=
  stdType_layer_tprodV finrankCoordinates a x w

/-- **The layer inflation is the standard type.** -/
theorem layerTensorEquiv_inflation (a : L.CuspidalLayerData) (x : J0 F (blkOf (layerShape a)))
    (w : PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ)) :
    layerTensorEquiv a (a.inflation ⟨_, stdToAut_layer_mem a x⟩ w) =
      stdType (layerDatum a) x (layerTensorEquiv a w) :=
  layerTensorEquiv_inflationV finrankCoordinates a x w

end Langlands.BushnellKutzko.SplitTypeJacquet
