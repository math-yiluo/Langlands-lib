import Langlands.BushnellKutzko.SplitTypeJacquet.LayerCoordinates
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardType

/-! # Standard coordinates for a lattice chain with cuspidal layer data

Let `L` be a lattice chain in an `F`-vector space `V` with `Module.finrank F V = m + 1`.
For cuspidal layer data `a`, `layerShapeV hV a` lists the layer ranks in reversed order,
`layerEquivV hV a` numbers the adapted basis by `Fin (m + 1)`, and `layerDatumV hV a` is
the finite cuspidal datum of the layer factors. Through `stdToAut L a.basis _ (layerEquivV hV a)`, the unit group
`J0 F (blkOf (layerShapeV hV a))` of the standard order maps into `U(𝔄)`
(`stdToAut_layer_memV`), and the inflation of the layer factors is the standard type of the datum
(`layerTensorEquiv_inflationV`). -/

open ValuativeRel Matrix Langlands.GeneralLinear Langlands.Geometric

noncomputable section

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- A chosen uniformizer of `𝔬_F`. -/
def unif : 𝒪[F] := (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose

theorem unif_irreducible : Irreducible (unif F) :=
  (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose_spec

variable {V : Type uV} [AddCommGroup V] [Module F V] {m : ℕ} (hV : Module.finrank F V = m + 1)
  {L : LatticeChain 𝒪[F] F V}

theorem layerRank_posV (a : L.CuspidalLayerData) (i : Fin L.period) :
    0 < a.rank i := by
  have := L.layer_nontrivial ((i : ℕ) : ℤ)
  obtain ⟨r⟩ := (a.basis i).index_nonempty
  exact Fin.pos r

include hV in
theorem layerRank_sumV (a : L.CuspidalLayerData) :
    ∑ i, a.rank (Fin.revPerm i) = m + 1 := by
  rw [Equiv.sum_comp Fin.revPerm a.rank]
  have h := Module.finrank_eq_card_basis (adaptedBasis L a.basis (unif_irreducible (F := F)))
  rw [hV, Fintype.card_sigma] at h
  simpa using h.symm

/-- The block shape with the layer ranks of `a` in reversed order. -/
def layerShapeV (a : L.CuspidalLayerData) : BlockShape (m + 1) where
  length := L.period
  size i := a.rank (Fin.revPerm i)
  positive _ := layerRank_posV a _
  sum_eq := layerRank_sumV hV a

/-- Standard coordinates numbered by the layers, the blocks being the layers in reversed
order. -/
def layerEquivV (a : L.CuspidalLayerData) :
    Fin (m + 1) ≃ Σ i : Fin L.period, Fin (a.rank i) :=
  (layerShapeV hV a).indexEquiv.symm.trans (Equiv.sigmaCongrLeft (β := fun i => Fin (a.rank i))
    Fin.revPerm)

theorem layerEquiv_fstV (a : L.CuspidalLayerData) (c : Fin (m + 1)) :
    (layerEquivV hV a c).1 = Fin.revPerm (blockIndex (layerShapeV hV a) c) := rfl

theorem layerEquiv_symm_applyV (a : L.CuspidalLayerData) (i : Fin L.period)
    (r : Fin (a.rank (Fin.revPerm i))) :
    (layerEquivV hV a).symm ⟨Fin.revPerm i, r⟩ = (layerShapeV hV a).index i r := by
  rw [Equiv.symm_apply_eq]
  change _ = Equiv.sigmaCongrLeft (β := fun i => Fin (a.rank i)) Fin.revPerm
    ((layerShapeV hV a).indexEquiv.symm ((layerShapeV hV a).indexEquiv ⟨i, r⟩))
  rw [Equiv.symm_apply_apply]
  rfl

theorem layerEquiv_lt_iffV (a : L.CuspidalLayerData) (c c' : Fin (m + 1)) :
    ((layerEquivV hV a c).1 : ℕ) < ((layerEquivV hV a c').1 : ℕ) ↔
      blkOf (layerShapeV hV a) c' < blkOf (layerShapeV hV a) c := by
  rw [layerEquiv_fstV, layerEquiv_fstV, ← Fin.lt_def, Fin.revPerm_apply, Fin.revPerm_apply,
    Fin.rev_lt_rev]
  rfl

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
/-- An irreducible cuspidal layer factor is equivalent to the chosen representative of its
class. -/
def factorEquivV (a : L.CuspidalLayerData) (i : Fin L.period) :
    Representation.Equiv (a.factor i)
      (VirtualCharacter.rep (CuspidalModelClass.ofRepresentation (a.factor i)
        (a.cuspidal i).1 (a.cuspidal i).2).val).ρ :=
  have h : classOf (VirtualCharacter.rep (CuspidalModelClass.ofRepresentation (a.factor i)
      (a.cuspidal i).1 (a.cuspidal i).2).val) = classOf (ofRepresentation (a.factor i)) :=
    VirtualCharacter.classOf_rep _
  (modelEquiv (a.factor i)).trans (equivOfIso ((classOf_eq_iff _ _).mp h).some.symm)

open Langlands.FiniteGeneralLinear in
/-- The finite cuspidal datum of the layer factors, in reversed order. -/
def layerDatumV (a : L.CuspidalLayerData) : HarishChandraDatum (m + 1) 𝓀[F] where
  shape := layerShapeV hV a
  label i := CuspidalModelClass.ofRepresentation (a.factor (Fin.revPerm i))
    (a.cuspidal _).1 (a.cuspidal _).2

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
private theorem factorClass_eq_of_label_eq {k : Type uF} [Field k] [Finite k] {r r' d d' : ℕ}
    (hr : 0 < r) (hr' : 0 < r') (f : Representation ℂ (GeneralLinear r k) (Fin d → ℂ))
    (f' : Representation ℂ (GeneralLinear r' k) (Fin d' → ℂ))
    (hf : f.IsIrreducible ∧ IsCuspidal f) (hf' : f'.IsIrreducible ∧ IsCuspidal f')
    (h : (⟨⟨r, hr⟩, CuspidalModelClass.ofRepresentation f hf.1 hf.2⟩ : PositiveCuspidalLabel k) =
      ⟨⟨r', hr'⟩, CuspidalModelClass.ofRepresentation f' hf'.1 hf'.2⟩) :
    (⟨r, (CuspidalRep.of f hf.1 hf.2).isoClass⟩ : Σ d : ℕ, CuspidalClass.{uF, 0} d k) =
      ⟨r', (CuspidalRep.of f' hf'.1 hf'.2).isoClass⟩ := by
  have hrr : r = r' := congrArg (fun x : PositiveCuspidalLabel k => x.1.val) h
  subst hrr
  have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  obtain ⟨e⟩ := (CuspidalModelClass.ofRepresentation_eq_iff f f' hf.1 hf'.1 hf.2 hf'.2).mp h'
  rw [(CuspidalRep.isoClass_eq_iff (CuspidalRep.of f hf.1 hf.2) (CuspidalRep.of f' hf'.1 hf'.2)).mpr
    ⟨e⟩]

/-- Two different layer classes give two different block labels. -/
theorem exists_blockLabel_neV (a : L.CuspidalLayerData)
    (h : ∃ i j, a.factorClass i ≠ a.factorClass j) :
    ∃ i j, (layerDatumV hV a).blockLabel i ≠ (layerDatumV hV a).blockLabel j := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨i', rfl⟩ := Fin.revPerm.surjective i
  obtain ⟨j', rfl⟩ := Fin.revPerm.surjective j
  exact ⟨i', j', fun hl => hij (factorClass_eq_of_label_eq _ _ _ _ (a.cuspidal _)
    (a.cuspidal _) hl)⟩

/-- The tensor product of the layer factors, reindexed in reversed order. -/
def layerTensorReindexV (a : L.CuspidalLayerData) :
    PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => Fin (a.dim (Fin.revPerm i)) → ℂ) :=
  PiTensorProduct.reindex ℂ (fun i => Fin (a.dim i) → ℂ) Fin.revPerm.symm

theorem layerTensorReindex_tprodV (a : L.CuspidalLayerData) (v : ∀ i, Fin (a.dim i) → ℂ) :
    layerTensorReindexV a (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => v (Fin.revPerm i)) :=
  PiTensorProduct.reindex_tprod _ _

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
/-- The reindexed tensor product transported to the chosen class representatives. -/
def layerTensorCongrV (a : L.CuspidalLayerData) :
    PiTensorProduct ℂ (fun i => Fin (a.dim (Fin.revPerm i)) → ℂ) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i => (VirtualCharacter.rep ((layerDatumV hV a).label i).val)) :=
  PiTensorProduct.congr fun i => (factorEquivV a (Fin.revPerm i)).toLinearEquiv

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
theorem layerTensorCongr_tprodV (a : L.CuspidalLayerData)
    (v : ∀ i, Fin (a.dim (Fin.revPerm i)) → ℂ) :
    layerTensorCongrV hV a (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => (factorEquivV a (Fin.revPerm i)).toLinearEquiv (v i)) :=
  PiTensorProduct.congr_tprod _ _

/-- The tensor product of the layer factors identified with the Levi tensor of the datum. -/
def layerTensorEquivV (a : L.CuspidalLayerData) :
    PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ) ≃ₗ[ℂ] (layerDatumV hV a).leviRep :=
  (layerTensorReindexV a).trans (layerTensorCongrV hV a)

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
theorem layerTensorEquiv_tprodV (a : L.CuspidalLayerData) (v : ∀ i, Fin (a.dim i) → ℂ) :
    layerTensorEquivV hV a (PiTensorProduct.tprod ℂ v) =
      (PiTensorProduct.tprod ℂ (fun i => (factorEquivV a (Fin.revPerm i)).toLinearEquiv
        (v (Fin.revPerm i))) :
          PiTensorProduct ℂ (fun i => (VirtualCharacter.rep ((layerDatumV hV a).label i).val))) :=
  (congrArg (layerTensorCongrV hV a) (layerTensorReindex_tprodV a v)).trans
    (layerTensorCongr_tprodV hV a _)

theorem stdToAut_layer_memV (a : L.CuspidalLayerData) (x : J0 F (blkOf (layerShapeV hV a))) :
    stdToAut L a.basis (unif_irreducible (F := F)) (layerEquivV hV a) x ∈ L.unitFiltration 0 :=
  (stdToAut_mem_unitFiltration_zero_iff L a.basis _ (layerEquivV hV a) (layerEquiv_lt_iffV hV a) x).mpr
    x.2

/-- On the layers, the reduction of the adapted action is the Levi part of the reduction of
the matrix. -/
theorem layerReduction_eq_leviProjectionV (a : L.CuspidalLayerData)
    (x : J0 F (blkOf (layerShapeV hV a))) (i : Fin L.period) :
    L.layerReduction a.basis ⟨_, stdToAut_layer_memV hV a x⟩ (Fin.revPerm i) =
      (layerShapeV hV a).leviProjection 𝓀[F] (redJ0 (layerShapeV hV a) x) i := by
  apply Matrix.GeneralLinearGroup.ext
  intro r s
  rw [layerReduction_stdToAut_apply L a.basis _ (layerEquivV hV a) (layerEquiv_lt_iffV hV a) x x.2
    (Fin.revPerm i) r s]
  change _ = ((redJ0 (layerShapeV hV a) x : GeneralLinear (m + 1) 𝓀[F]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) ((layerShapeV hV a).index i r)
      ((layerShapeV hV a).index i s)
  rw [coe_redJ0, red_apply _ _ _ ((Valuation.mem_integer_iff _ _).mpr (x.2.1 _ _).1)]
  simp only [layerEquiv_symm_applyV]

theorem inflation_tprodV (a : L.CuspidalLayerData) (g : L.unitFiltration 0)
    (v : ∀ i, Fin (a.dim i) → ℂ) :
    a.inflation g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => a.factor i (L.layerReduction a.basis g i) (v i)) :=
  PiTensorProduct.map_tprod _ _

open Langlands.FiniteGeneralLinear Langlands.FiniteRep in
theorem stdType_layer_tprodV (a : L.CuspidalLayerData) (x : J0 F (blkOf (layerShapeV hV a)))
    (w : ∀ i, (VirtualCharacter.rep ((layerDatumV hV a).label i).val)) :
    stdType (layerDatumV hV a) x (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (fun i => (VirtualCharacter.rep ((layerDatumV hV a).label i).val).ρ
        ((layerShapeV hV a).leviProjection 𝓀[F] (redJ0 (layerShapeV hV a) x) i) (w i)) :=
  FiniteTensor.external_tprod _ _ _

/-- **The layer inflation is the standard type.** -/
theorem layerTensorEquiv_inflationV (a : L.CuspidalLayerData) (x : J0 F (blkOf (layerShapeV hV a)))
    (w : PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ)) :
    layerTensorEquivV hV a (a.inflation ⟨_, stdToAut_layer_memV hV a x⟩ w) =
      stdType (layerDatumV hV a) x (layerTensorEquivV hV a w) := by
  have key : (layerTensorEquivV hV a).toLinearMap ∘ₗ a.inflation ⟨_, stdToAut_layer_memV hV a x⟩ =
      stdType (layerDatumV hV a) x ∘ₗ (layerTensorEquivV hV a).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine ((congrArg (layerTensorEquivV hV a) (inflation_tprodV a _ v)).trans
      (layerTensorEquiv_tprodV hV a _)).trans ?_
    refine Eq.trans ?_ (congrArg (stdType (layerDatumV hV a) x) (layerTensorEquiv_tprodV hV a v)).symm
    refine Eq.trans ?_ (stdType_layer_tprodV hV a x _).symm
    congr 1
    funext i
    have h := (factorEquivV a (Fin.revPerm i)).toIntertwiningMap.isIntertwining _ _
      (L.layerReduction a.basis ⟨_, stdToAut_layer_memV hV a x⟩ (Fin.revPerm i)) (v (Fin.revPerm i))
    exact h.trans (congrArg (fun g => (FiniteRep.VirtualCharacter.rep
      ((layerDatumV hV a).label i).val).ρ g ((factorEquivV a (Fin.revPerm i)) (v (Fin.revPerm i))))
      (layerReduction_eq_leviProjectionV hV a x i))
  exact LinearMap.congr_fun key w

end Langlands.BushnellKutzko.SplitTypeJacquet
