import Langlands.Endoscopy.Classification.LocalAubertPinned
import Langlands.Endoscopy.Classification.LocalPrincipalCutWeights
import Langlands.Endoscopy.Classical.SelfDualBlocks
import Langlands.BaseChange.TwistedVanDijk.LevelExistence
import Langlands.LocalField.PadicTowerModuleTopology

/-! # Pinned central rays with a field involution -/

set_option autoImplicit false
noncomputable section
namespace Langlands.Endoscopy.Classification
open CoTempered TwistedAubert GeneralLinear PrincipalCuts BaseChange Aubert.ActualCutComplex
open Langlands.LocalFactor CommonClosure SimultaneousTransfer
open scoped PadicField.CanonicalLocalField PointInstances Classical
universe u v w i g r o a b d k

namespace PrincipalCuts
section
variable {F : Type u} [Field F] {E : Type b} [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {n : ℕ}

private theorem opposite_aut (A : BlockShape n) (g : GeneralLinear n E) :
    entrywiseAut σ n g ∈ A.oppositeUnipotentSubgroup E ↔ g ∈ A.oppositeUnipotentSubgroup E := by
  rw [SelfDualBlocks.mem_oppositeUnipotentSubgroup_iff_coordinateBlock,
    SelfDualBlocks.mem_oppositeUnipotentSubgroup_iff_coordinateBlock]
  have h (i j : Fin n) : σ ((1 : Matrix (Fin n) (Fin n) E) i j) =
      (1 : Matrix (Fin n) (Fin n) E) i j := by simp [Matrix.one_apply]
  refine and_congr ?_ ?_
  · simp only [entrywiseAut_apply_apply, map_eq_zero_iff σ σ.injective]
  · apply forall_congr'; intro i
    apply forall_congr'; intro j
    apply forall_congr'; intro _
    rw [entrywiseAut_apply_apply, ← h i j, σ.injective.eq_iff, h i j]

private theorem scalar_aut (A : BlockShape n) (π : Eˣ) (hπ : σ (π : E) = π) :
    let c : Fin A.length → Eˣ := fun i => π ^ cutWeight A i
    entrywiseAut σ n (A.blockScalar E c) = A.blockScalar E c := by
  intro c
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [entrywiseAut_apply_apply, A.coe_blockScalar, Matrix.diagonal_apply]
  split <;> simp [c, Units.val_zpow_eq_zpow_val, hπ]

variable [TopologicalSpace F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [IsModuleTopology F E]

private theorem level_aut (j : ℕ) {g : GeneralLinear n E} (hg : g ∈ rankPrincipalLevel E n j) :
    entrywiseAut σ n g ∈ rankPrincipalLevel E n j := by
  cases n with
  | zero => rw [eq_one_of_rank_zero E (entrywiseAut σ 0 g)]; exact one_mem _
  | succ m => exact TwistedVanDijk.entrywiseAut_mem_principalLevelSubgroup σ m j hg

/-- Extend the ordinary matrix ray to the pinned twist with a field involution.
The scale can be any contracting unit fixed by this involution. -/
theorem fieldRay (base : PinnedRayStatement.{b}) (hσ : σ * σ = 1)
    (s : Cuts n) (hs : reflect s = s) (π : Eˣ) (hπ : σ (π : E) = π)
    (hsmall : ValuativeRel.valuation E (π : E) < 1) :
    let A := shape s
    let c : Fin A.length → Eˣ := fun i => π ^ cutWeight A i
    let v := ValuativeRel.valuation E
    (∀ g, glTwist σ n hσ g ∈ A.oppositeUnipotentSubgroup E ↔ g ∈ A.oppositeUnipotentSubgroup E) ∧
    (∀ j g, glTwist σ n hσ g ∈ rankPrincipalLevel E n j ↔ g ∈ rankPrincipalLevel E n j) ∧
    glTwist σ n hσ (A.blockScalar E c) = A.blockScalar E c ∧
    ∀ i j, i < j → v (c i : E) < v (c j : E) := by
  obtain ⟨ho,hl,hc⟩ := base (F := E) s hs
  obtain ⟨fixed,ordered⟩ := hc π hsmall
  refine ⟨fun g => (ho _).trans (opposite_aut σ _ g),?_,?_,ordered⟩
  · intro j g
    apply (hl (j) (entrywiseAut σ n g)).trans
    refine ⟨fun h => ?_,level_aut σ j⟩
    have h' := level_aut σ j h
    rw [← entrywiseAut_mul_apply, hσ, entrywiseAut_one_apply] at h'
    exact h'
  · change Shimura.KottwitzDual.twist n E (entrywiseAut σ n _) = _
    rw [scalar_aut σ _ π hπ]
    exact fixed

end
end PrincipalCuts
namespace PacketTable

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {P : StarPlace.{b,u} W}
    {M : StarFieldModels P B} {C : ParameterCharts.{u,v,w,i,g,r,o,a,b,d,k} D z M}
    {β : ℂ} (J : C.Pinned β) {s : Cuts x.G.degree}

namespace ParameterCharts.Pinned

/-- Pull the prescribed central block scalar back through the normalized Levi chart. -/
def central (hs : reflect s = s) (π : P.E.fieldˣ) : Subgroup.center (J.cuts s hs).M.X := by
  let := (fieldData P.F P.E).topology
  let R := J.cuts s hs
  let c : Fin (shape s).length → P.E.fieldˣ := fun i => π ^ cutWeight (shape s) i
  refine ⟨R.e.symm ((shape s).blockScalarLevi P.E.field c), Subgroup.mem_center_iff.mpr ?_⟩
  intro y
  apply R.e.injective
  rw [map_mul, map_mul, R.e.apply_symm_apply]
  exact ((shape s).blockScalarLevi_commute _ _ _).symm

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

set_option maxHeartbeats 1900000 in
/-- The twisted part of the matrix criterion now requires the geometric
matrix powers on the prescribed orbit model. -/
theorem matrixRay (base : PinnedRayStatement.{b}) (hs : reflect s = s) (π : P.E.fieldˣ)
    (fixed : C.ctx.σ (π : P.E.field) = π)
    (small : letI := (fieldData P.F P.E).valuativeRel
             ValuativeRel.valuation P.E.field (π : P.E.field) < 1)
    (X : ℕ → Set (J.cuts s hs).M.X) :
    letI := C.ga; letI := C.gt; letI := C.gh
    letI := C.ta; letI := C.tt; letI := C.th
    letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
    letI := (fieldData P.F P.E).topology
    let R := J.cuts s hs
    let A := shape s
    let c : Fin A.length → P.E.fieldˣ := fun i => π ^ cutWeight A i
    MatrixPowers C.G R.data C.charts.C'.sourceModel true A J.X.Y.target.symm.toMonoidHom c X →
    R.MatrixRay C.charts.C'.sourceModel (J.central hs π) X := by
  let := (fieldData P.F P.E).topology
  let := (fieldData P.F P.E).valuativeRel
  let := (fieldData P.F P.E).localField
  let := C.ga; let := C.gt; let := C.gh
  let := C.ta; let := C.tt; let := C.th
  let := C.oldGL; let := C.oldGroup; let := C.newGL; let := C.newGroup
  let : Algebra (Padic P.p) P.E.field := (P.E.asPadicField (p := P.p)).algebra
  let : IsScalarTower (Padic P.p) P.F.Carrier P.E.field := IsScalarTower.of_algebraMap_eq' rfl
  let : IsModuleTopology P.F.Carrier P.E.field :=
    PadicField.padicTowerModuleTopology P.p P.F (P.E.asPadicField (p := P.p))
  obtain ⟨ho,hl,hc,hv⟩ := fieldRay C.ctx.σ base C.ctx.square s hs π fixed small
  dsimp only
  intro h
  refine ⟨J.involutive,fun g => ?_,fun j _ g => ?_,_,?_,?_,hv,h⟩
  · rw [J.twist]; exact ho g
  · rw [J.twist]; exact hl j g
  · exact (J.cuts s hs).e.apply_symm_apply _
  · rw [J.twist]; exact hc

end ParameterCharts.Pinned
end PacketTable
end Langlands.Endoscopy.Classification
