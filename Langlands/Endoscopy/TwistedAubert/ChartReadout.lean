import Langlands.Endoscopy.TwistedAubert.SortedChart
import Langlands.Endoscopy.TwistedAubert.GradeTests

/-! # Compact evaluation of the refined row induction -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric NormalizedIntertwining Aubert.ActualCutComplex
open scoped Classical
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n : ℕ}
  {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns) {s : Cuts n}
local notation "𝕋" => E.canonicalTopologicalData
local notation "C" => Aubert.ActualCutComplex.shape s
local instance readoutTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance readoutTopGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n
variable (O : SupportOrder E.canonicalTopologicalData L.shape (Aubert.ActualCutComplex.shape s)) (i : Fin O.length)
    (x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)) (hx : x.cell.val = O.index i) (D : x.OrbitData E.canonicalTopologicalData)
local notation "V" => ObjectRepFiltration.gradedRepresentation (L.support O) i
local notation "M" => maximalCompactLevi E.canonicalTopologicalData (Aubert.ActualCutComplex.shape s)
local notation "F" => Representation.Equiv.toLinearEquiv (CuspidalSupport.fullRefinedJacquetEquiv 𝕋 L.shape D.S
  (x.source_full D.S (And.left (And.right D.source))) (blockTensorRepresentation 𝕋 L.shape L.blocks))

/-- Read a support grade in the original tensor order by evaluating its refined
induction model at the identity of the row Levi. -/
def rowReadout : V →ₗ[ℂ] BlockTensor 𝕋 L.shape L.blocks := by
  letI := (𝕋).valuativeRel
  letI := (𝕋).localField
  letI := (𝕋).leviTopologicalGroup C
  refine { toFun := fun v => F (((L.rowChart O i x hx D).toLinearEquiv v).val.val 1)
           map_add' := ?_, map_smul' := ?_ }
  · intro v w
    rw [map_add]
    exact map_add F _ _
  · intro r v
    rw [map_smul]
    exact map_smul F _ _

theorem rowReadout_at_one (f : piece (L.support O) i) :
    L.rowReadout O i x hx D (gradeAt (L.support O) i 1 f) =
      (PiTensorProduct.reindex ℂ (fun j => (L.blocks j : Type (max u v))) x.order).symm
        (inducedEval (T := 𝕋) (B := permutedShape L.shape x.order) (π := permutedBlocks (T := 𝕋) (B := L.shape) x.order L.blocks) (s := 0)
          ((L.sortedChart O i x hx D).toLinearEquiv f) 1) := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let := (𝕋).leviTopologicalGroup C
  apply (LinearEquiv.eq_symm_apply _).mpr
  exact (L.sortedChart_eval O i x hx D f 1).symm

theorem rowReadout_translate (v : V) (k : (C).Levi E.Carrier) :
    letI := (𝕋).valuativeRel
    letI := (𝕋).localField
    letI := (𝕋).leviTopologicalGroup C
    L.rowReadout O i x hx D ((V).ρ k v) =
      F (((L.rowChart O i x hx D).toLinearEquiv v).val.val k) := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let := (𝕋).leviTopologicalGroup C
  have h := (L.rowChart O i x hx D).toIntertwiningMap.isIntertwining _ _ k v
  change (L.rowChart O i x hx D).toLinearEquiv ((V).ρ k v) = _ at h
  change F (((L.rowChart O i x hx D).toLinearEquiv ((V).ρ k v)).val.val 1) = _
  rw [h]
  change F (((L.rowChart O i x hx D).toLinearEquiv v).val.val (1 * k)) = _
  rw [one_mul]

theorem rowReadout_separates (v : V)
    (h : ∀ k : M, L.rowReadout O i x hx D ((V).ρ k.val v) = 0) : v = 0 := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let := (𝕋).leviTopologicalGroup C
  let f := (L.rowChart O i x hx D).toLinearEquiv v
  have hcompact (k : M) : f.val.val k.val = 0 := by
    apply (F).map_eq_zero_iff.mp
    exact (L.rowReadout_translate O i x hx D v k.val).symm.trans (h k)
  apply (L.rowChart O i x hx D).toLinearEquiv.injective
  rw [map_zero]
  apply Subtype.ext
  apply Subtype.ext
  funext l
  change f.val.val l = 0
  choose q hq k hk heq using fun j => exists_parabolic_mul_maximalCompact 𝕋 (D.R j) (l j)
  let b : refinedParabolic E.Carrier C D.R := ⟨q, fun j _ => hq j⟩
  let t : M := ⟨k, fun j _ => hk j⟩
  have hl : l = b.val * t.val := funext heq
  rw [hl]
  refine (f.val.property b t.val).trans ?_
  rw [hcompact, map_zero]

/-- A vector in the upper step represents the same grade class whether we
first transport the vector or first pass to the support quotient. -/
theorem supportVector_eq_class (a : Y.A) (ha : a ∈ L.sections O i.succ) :
    L.supportVector O i a ha = L.supportClass O i ⟨L.equiv a,ha⟩ := by
  let e := Representation.equivOfIso (L.supportGradedIso O i)
  apply e.symm.injective
  exact (e.toLinearEquiv.symm_apply_apply (parabolicJacquetSupportClass 𝕋 L.shape C
    O.cells i L.source ⟨L.equiv a,ha⟩)).symm

/-- The orbital representative works for all row translates simultaneously. -/
theorem rowReadout_orbit (a : Y.A) (ha : a ∈ L.sections O i.succ) :
    letI := (𝕋).valuativeRel
    letI := (𝕋).localField
    letI := (𝕋).leviTopologicalGroup C
    ∃ g : Induction.CompactFunctions (parabolicOrbitStabilizer E.Carrier L.shape C x.cell.val.val)
      (parabolicOrbitCoefficient E.Carrier L.shape C x.cell.val.val ((𝕋).leviHalfModulus L.shape)
        L.source.representation),
      (∀ q : (C).parabolic E.Carrier, Induction.eval _ _ g.val q =
        L.value a ((permutation n E.Carrier x.cell.val.val)⁻¹ * q.val)) ∧
      ∀ l : (C).Levi E.Carrier, L.rowReadout O i x hx D ((V).ρ l (L.supportVector O i a ha)) =
        x.orbitValue D L.source g l := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let := (𝕋).leviTopologicalGroup C
  obtain ⟨g,hg,he⟩ := L.rowChart_eval O i x hx D ⟨L.equiv a,ha⟩
  refine ⟨g,hg,fun l => ?_⟩
  rw [L.supportVector_eq_class O i a ha]
  exact (L.rowReadout_translate O i x hx D _ l).trans (he l)

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
