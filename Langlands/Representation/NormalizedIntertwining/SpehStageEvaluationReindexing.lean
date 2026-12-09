import Langlands.Representation.NormalizedIntertwining.SpehInductionStageEvaluations
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Tensor.ProductFiltration
import Langlands.Representation.NormalizedIntertwining.RefinementInversions

/-! Compatibility of the coefficient evaluation with moving whole blocks. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic

universe uF uV

section Coordinates

variable {N : ℕ} (C B : BlockShape N) (S : BlockRefinement B)
  (e : ((i : Fin B.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length))

/-- The refined position of an inner block after both reorderings. -/
def permutedRefinementCoordinates :
    ((i : Fin (permutedShape B σ).length) × Fin ((permutedRefinement B S σ) i).length) ≃
      Fin (permutedShape C τ).length :=
  (Equiv.sigmaCongrLeft (β := fun i : Fin B.length => Fin (S i).length) σ.symm).trans
    (e.trans τ)

theorem permutedRefinementCoordinates_apply_symm
    (i : Fin B.length) (j : Fin (S (σ⁻¹ i)).length) :
    τ⁻¹ (permutedRefinementCoordinates C B S e σ τ ⟨i, j⟩) = e ⟨σ⁻¹ i, j⟩ :=
  τ.symm_apply_apply _

include hs in
/-- The rank agreement is preserved under the two reorderings. -/
theorem permutedRefinementCoordinates_size
    (a : (i : Fin (permutedShape B σ).length) × Fin ((permutedRefinement B S σ) i).length) :
    ((permutedRefinement B S σ) a.1).size a.2 =
      (permutedShape C τ).size (permutedRefinementCoordinates C B S e σ τ a) := by
  obtain ⟨i, j⟩ := a
  exact (hs ⟨σ⁻¹ i, j⟩).trans
    (congrArg C.size (permutedRefinementCoordinates_apply_symm C B S e σ τ i j).symm)

end Coordinates

section Evaluation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (C B : BlockShape N) (S : BlockRefinement B)
  (e : ((i : Fin B.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length))
  (ξ : Blocks.{uF, uV} T C)

private def rankCastIndexCongr {r : ℕ} {a b : Fin C.length}
    (h : a = b) (ha : r = C.size a) (hb : r = C.size b) :
    letI := T.topology
    CategoryTheory.Iso
      (ha.symm ▸ ξ a : SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier))
      (hb.symm ▸ ξ b : SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)) := by
  let := T.topology
  subst b
  exact CategoryTheory.Iso.refl _

private theorem rankCastIndexCongr_apply {r : ℕ} {a b : Fin C.length}
    (h : a = b) (ha : r = C.size a) (hb : r = C.size b) :
    letI := T.topology
    ∀ v : ∀ i, ξ i,
      SmoothRep.equivOfIso (rankCastIndexCongr T C ξ h ha hb)
        (FiniteTensor.rankCastLinearEquiv F T ha (ξ a) (v a)) =
      FiniteTensor.rankCastLinearEquiv F T hb (ξ b) (v b) := by
  let := T.topology
  subst b
  intro v
  rfl

local notation "B₁" => permutedShape B σ
local notation "C₁" => permutedShape C τ
local notation "S₁" => permutedRefinement B S σ
local notation "e₁" => permutedRefinementCoordinates C B S e σ τ
local notation "hs₁" => permutedRefinementCoordinates_size C B S e hs σ τ
local notation "ξ₁" => permutedBlocks τ ξ
local notation "A" => orderedRefinementTensorFactors F T C B S e hs ξ
local notation "A₁" => orderedRefinementTensorFactors F T C₁ B₁ S₁ e₁ hs₁ ξ₁

set_option backward.isDefEq.respectTransparency.types false in
/-- The inner inducing action is carried to the permuted refinement by the
coordinate identities on its rank-transported factors. -/
def permutedRefinementLeviEquiv (i : Fin B.length) :
    letI := T.topology
    (A (σ⁻¹ i)).representation.Equiv (A₁ i).representation := by
  let := T.topology
  exact FiniteTensorFiltration.externalCongr (fun j =>
    SmoothRep.equivOfIso (rankCastIndexCongr T C ξ
      (permutedRefinementCoordinates_apply_symm C B S e σ τ i j).symm
      (hs ⟨σ⁻¹ i, j⟩) (hs₁ ⟨i, j⟩)))

/-- The comparison of the normalized inner inductions after reordering. -/
def permutedRefinementInnerEquiv (i : Fin B.length) :
    (RefinedInductionTensor.blockRepresentations F T B S A (σ⁻¹ i)).Equiv
      (RefinedInductionTensor.blockRepresentations F T B₁ S₁ A₁ i) :=
  T.normalizedParabolicInducedEquiv (S₁ i) (permutedRefinementLeviEquiv T C B S e hs σ τ ξ i)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
private theorem glRefinementLinearEquiv_reindex :
    letI := T.topology
    ∀ z : BlockTensor T C ξ,
      FiniteTensor.glRefinementLinearEquiv F T C₁ B₁ S₁ e₁ hs₁ ξ₁
        (PiTensorProduct.reindex ℂ (fun j => (ξ j : Type uV)) τ z) =
      PiTensorProduct.map
        (fun i => (permutedRefinementLeviEquiv T C B S e hs σ τ ξ i).toLinearEquiv.toLinearMap)
        (PiTensorProduct.reindex ℂ (fun i => (A i : Type uV)) σ
          (FiniteTensor.glRefinementLinearEquiv F T C B S e hs ξ z)) := by
  let := T.topology
  let R := FiniteTensor.glRefinementLinearEquiv F T C B S e hs ξ
  let R' := FiniteTensor.glRefinementLinearEquiv F T C₁ B₁ S₁ e₁ hs₁ ξ₁
  let q := PiTensorProduct.reindex ℂ (fun j => (ξ j : Type uV)) τ
  let r := PiTensorProduct.reindex ℂ (fun i => (A i : Type uV)) σ
  let L := PiTensorProduct.map
    (fun i => (permutedRefinementLeviEquiv T C B S e hs σ τ ξ i).toLinearEquiv.toLinearMap)
  change ∀ z, (R'.toLinearMap.comp q.toLinearMap) z =
    (L.comp (r.toLinearMap.comp R.toLinearMap)) z
  suffices h : R'.toLinearMap.comp q.toLinearMap = L.comp (r.toLinearMap.comp R.toLinearMap) by
    rw [h]
    exact fun _ => rfl
  ext v
  change R' (q (PiTensorProduct.tprod ℂ v)) = L (r (R (PiTensorProduct.tprod ℂ v)))
  let w : ∀ i, (A i : Type uV) := fun i =>
    PiTensorProduct.tprod ℂ (fun j =>
      FiniteTensor.rankCastLinearEquiv F T (hs ⟨i, j⟩) (ξ (e ⟨i, j⟩)) (v (e ⟨i, j⟩)))
  have hR : R (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ w :=
    FiniteTensor.glRefinementLinearEquiv_tprod F T C B S e hs ξ v
  have hq : q (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ (fun i => v (τ⁻¹ i)) :=
    PiTensorProduct.reindex_tprod τ v
  have hr : r (PiTensorProduct.tprod ℂ w) = PiTensorProduct.tprod ℂ (fun i => w (σ⁻¹ i)) :=
    PiTensorProduct.reindex_tprod σ w
  have hL := PiTensorProduct.map_tprod
    (fun i => (permutedRefinementLeviEquiv T C B S e hs σ τ ξ i).toLinearEquiv.toLinearMap)
    (fun i => w (σ⁻¹ i))
  refine (congrArg R' hq).trans
    ((FiniteTensor.glRefinementLinearEquiv_tprod F T C₁ B₁ S₁ e₁ hs₁ ξ₁
      (fun i => v (τ⁻¹ i))).trans ?_)
  refine Eq.trans ?_ (hL.symm.trans (congrArg L (hr.symm.trans (congrArg r hR.symm))))
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext i
  let φ := fun j => (SmoothRep.equivOfIso (rankCastIndexCongr T C ξ
    (permutedRefinementCoordinates_apply_symm C B S e σ τ i j).symm
    (hs ⟨σ⁻¹ i, j⟩) (hs₁ ⟨i, j⟩))).toLinearEquiv
  change _ = PiTensorProduct.congr φ (w (σ⁻¹ i))
  refine Eq.trans ?_ (PiTensorProduct.congr_tprod φ _).symm
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext j
  exact (rankCastIndexCongr_apply T C ξ
    (permutedRefinementCoordinates_apply_symm C B S e σ τ i j).symm
    (hs ⟨σ⁻¹ i, j⟩) (hs₁ ⟨i, j⟩) v).symm

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluating the reordered inner sections and flattening yields the fine
reordering of the original coefficient evaluation. -/
theorem orderedRefinementTensorEvaluation_reindex :
    letI := T.topology
    ∀ z : PiTensorProduct ℂ (RefinedInductionTensor.BlockFunctions F T B S A),
      orderedRefinementTensorEvaluation T C₁ B₁ S₁ e₁ hs₁ ξ₁
        (PiTensorProduct.map (fun i =>
          (permutedRefinementInnerEquiv T C B S e hs σ τ ξ i).toLinearEquiv.toLinearMap)
          (PiTensorProduct.reindex ℂ (RefinedInductionTensor.BlockFunctions F T B S A) σ z)) =
      PiTensorProduct.reindex ℂ (fun j => (ξ j : Type uV)) τ
        (orderedRefinementTensorEvaluation T C B S e hs ξ z) := by
  let := T.topology
  let : ∀ i : Fin B.length, IsTopologicalGroup (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearTopologicalGroup (B.size i)
  let R := FiniteTensor.glRefinementLinearEquiv F T C B S e hs ξ
  let R' := FiniteTensor.glRefinementLinearEquiv F T C₁ B₁ S₁ e₁ hs₁ ξ₁
  let q := PiTensorProduct.reindex ℂ (fun j => (ξ j : Type uV)) τ
  let r := PiTensorProduct.reindex ℂ (fun i => (A i : Type uV)) σ
  let s := PiTensorProduct.reindex ℂ (RefinedInductionTensor.BlockFunctions F T B S A) σ
  let L := PiTensorProduct.map
    (fun i => (permutedRefinementLeviEquiv T C B S e hs σ τ ξ i).toLinearEquiv.toLinearMap)
  let J := PiTensorProduct.map
    (fun i => (permutedRefinementInnerEquiv T C B S e hs σ τ ξ i).toLinearEquiv.toLinearMap)
  let D := PiTensorProduct.map (fun i => Induction.FiniteProductTensorBijective.evalLinear
    ((S i).parabolic F.Carrier) (RefinedInductionTensor.blockInducingRepresentation F T B S A i) 1)
  let D' := PiTensorProduct.map (fun i => Induction.FiniteProductTensorBijective.evalLinear
    ((S₁ i).parabolic F.Carrier)
      (RefinedInductionTensor.blockInducingRepresentation F T B₁ S₁ A₁ i) 1)
  intro z
  change R'.symm (D' (J (s z))) = q (R.symm (D z))
  apply R'.injective
  rw [LinearEquiv.apply_symm_apply]
  change D' (J (s z)) = R' (q (R.symm (D z)))
  rw [glRefinementLinearEquiv_reindex T C B S e hs σ τ ξ, LinearEquiv.apply_symm_apply]
  have h : D'.comp (J.comp s.toLinearMap) = L.comp (r.toLinearMap.comp D) := by
    ext v
    change D' (J (s (PiTensorProduct.tprod ℂ v))) = L (r (D (PiTensorProduct.tprod ℂ v)))
    dsimp only [D, D', J, L, s, r]
    simp only [PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
    refine (PiTensorProduct.map_tprod (fun i : Fin (B₁).length =>
      Induction.FiniteProductTensorBijective.evalLinear ((S₁ i).parabolic F.Carrier)
        (RefinedInductionTensor.blockInducingRepresentation F T B₁ S₁ A₁ i) 1)
      (fun i => permutedRefinementInnerEquiv T C B S e hs σ τ ξ i (v (σ⁻¹ i)))).trans ?_
    rfl
  exact DFunLike.congr_fun h z

end Evaluation

end Langlands.NormalizedIntertwining
