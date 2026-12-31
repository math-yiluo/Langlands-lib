import Langlands.Endoscopy.TwistedAubert.AlignedRows
import Langlands.Endoscopy.TwistedAubert.GroupedColumns
import Langlands.Endoscopy.TwistedAubert.OrderedKernel

/-! # The kernel condition from a pinned pullback on grouped columns -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear NormalizedIntertwining TwistedGL Aubert.ActualCutComplex
universe u v w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n r : ℕ} {M : BlockShape n}
    {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns)
    (R : RowRefinement L.shape M)
local instance pullbackTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance pullbackTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing E.canonicalTopologicalData
local notation "D" => E.canonicalTopologicalData

/-- Actual column factors in one row, with ranks transported by the refinement. -/
abbrev rowBlocks (j : Fin M.length) : Blocks.{u,max u v} D (R.inner j) :=
  fun k => (R.size ⟨j,k⟩).symm ▸ L.blocks (R.index ⟨j,k⟩)

open Parabolic.RefinedInductionTensor

section Zero
variable (S : Geometric.BlockRefinement M)
    (coeff : Parabolic.RefinedInductionTensor.Factors.{u,v} E E.canonicalTopologicalData M S)

/-- The normalized products in the individual rows of a refinement. -/
abbrev rowInductions : Blocks.{u,max u v} D M :=
  fun j => SmoothRep.of (blockRepresentations E D M S coeff j)
    ((D).isSmooth_normalizedParabolicInduced (S j) (coeff j).representation)

set_option maxHeartbeats 1800000 in
private def toZero : Representation.Equiv
    ((D).normalizedParabolicInduced M (externalRepresentation E D M S coeff))
    (NormalizedIntertwining.induced D M (rowInductions (E := E) S coeff) 0).representation :=
  (D).normalizedProductInducedEquiv M
    (σ := blockRepresentations E D M S coeff)
    (fun i => (zeroTwistEquiv D (rowInductions (E := E) S coeff) i).symm)

set_option maxHeartbeats 1800000 in
private theorem toZero_eval (x) :
    inducedEval ((toZero (E := E) S coeff).toLinearEquiv x) 1 = Induction.eval _ _ x 1 := by
  change PiTensorProduct.map (fun i => (LinearEquiv.refl ℂ (BlockFunctions E D M S coeff i)).toLinearMap)
    (Induction.eval _ _ x 1) = _
  rw [show (fun i => (LinearEquiv.refl ℂ (BlockFunctions E D M S coeff i)).toLinearMap) =
    fun i => LinearMap.id from rfl, PiTensorProduct.map_id]
  rfl

end Zero

/-- The collection of induced representations on the coarse blocks. -/
abbrev groupedBlocks : Blocks.{u,max u v} D M :=
  rowInductions (E := E) R.inner (Parabolic.orderedRefinementTensorFactors E D L.shape M R.inner
    R.index R.size L.blocks)

set_option maxHeartbeats 1500000 in
private def firstChart : Y.A.representation.Equiv
    ((D).normalizedProductInduced L.shape (fun i => (L.blocks i).representation)) :=
  L.equiv

variable {K : Type w} [Field K] [Algebra K E.Carrier] (c : E.Carrier ≃ₐ[K] E.Carrier)
    (hc : c * c = 1) (hcont : Continuous c)

/-- Reversal of the coarse list matches the pinned twists of the row inductions. -/
def GroupedPairing : Prop :=
  ∀ i : Fin M.length, ∃ a : M.size i.rev = M.size i,
    ZeroParameter.Related (E := E) a
      (SmoothRep.pullback (glTwistContinuous c (M.size i.rev) hc hcont) (L.groupedBlocks R i.rev))
      (L.groupedBlocks R i)

set_option maxHeartbeats 1800000 in
private theorem grouped_equiv_aux (π : Blocks.{u,max u v} D M)
    (Z : Y.A.representation.Equiv (NormalizedIntertwining.induced D M π 0).representation)
    (hz : ∀ x, inducedEval (Z.toLinearEquiv x) 1 = 0 ↔
      ∀ a ∈ M.parabolic E.Carrier, L.value x a = 0) (hm : M.reverse = M)
    (hg : ∀ i : Fin M.length, ∃ a : M.size i.rev = M.size i,
      ZeroParameter.Related (E := E) a
        (SmoothRep.pullback (glTwistContinuous c (M.size i.rev) hc hcont) (π i.rev)) (π i)) :
    ∃ e : Representation.Equiv (Y.A.representation.comp (glTwist c n hc).toMonoidHom)
      Y.A.representation, ∀ x,
        (∀ a ∈ M.parabolic E.Carrier, L.value (e x) a = 0) ↔
        (∀ a ∈ M.parabolic E.Carrier, L.value x a = 0) := by
  obtain ⟨P⟩ := (pinnedPullback E c hc hcont M π 0).1
  let τ := thetaBlocks E c hc hcont M π
  have hs : thetaParameter (0 : Fin M.length → ℂ) = 0 := by
    funext i
    simp [thetaParameter]
  obtain ⟨f,hf⟩ := ZeroParameter.compare τ π hm _ hs hg
  let e₀ := CuspidalSupport.equivComp Z (glTwist c n hc).toMonoidHom
  refine ⟨((e₀.trans P.equiv).trans f).trans Z.symm, fun x => ?_⟩
  rw [← hz, ← hz]
  change inducedEval (Z.toLinearEquiv (Z.toLinearEquiv.symm (f.toLinearEquiv
    (P.equiv.toLinearEquiv (Z.toLinearEquiv x))))) 1 = 0 ↔ _
  rw [LinearEquiv.apply_symm_apply]
  refine (hf (P.equiv.toLinearEquiv (Z.toLinearEquiv x))).trans ?_
  have he := P.eval (Z.toLinearEquiv x) 1
  rw [map_one] at he
  refine (iff_of_eq (congrArg (· = 0) he)).trans ?_
  exact (thetaTensor E c hc hcont M π).map_eq_zero_iff

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1800000 in
private theorem grouped_equiv_rows (S : Geometric.BlockRefinement M)
    (coeff : Factors.{u,max u v} E D M S)
    (W : Y.A.representation.Equiv
      ((D).normalizedParabolicInduced M (externalRepresentation E D M S coeff)))
    (hw : ∀ x, Induction.eval _ _ (W x) 1 = 0 ↔
      ∀ a ∈ M.parabolic E.Carrier, L.value x a = 0) (hm : M.reverse = M)
    (hg : ∀ i : Fin M.length, ∃ a : M.size i.rev = M.size i,
      ZeroParameter.Related (E := E) a
        (SmoothRep.pullback (glTwistContinuous c (M.size i.rev) hc hcont)
          (rowInductions (E := E) S coeff i.rev)) (rowInductions (E := E) S coeff i)) :
    ∃ e : Representation.Equiv (Y.A.representation.comp (glTwist c n hc).toMonoidHom)
      Y.A.representation, ∀ x,
        (∀ a ∈ M.parabolic E.Carrier, L.value (e x) a = 0) ↔
        (∀ a ∈ M.parabolic E.Carrier, L.value x a = 0) :=
  L.grouped_equiv_aux c hc hcont (rowInductions (E := E) S coeff)
    (W.trans (toZero (E := E) S coeff))
    (fun x => (iff_of_eq (congrArg (· = 0) (toZero_eval (E := E) S coeff (W x)))).trans (hw x))
    hm hg

set_option maxHeartbeats 1800000 in
theorem grouped_equiv (h : R.Ordered) (hm : M.reverse = M)
    (hg : L.GroupedPairing R c hc hcont) :
    ∃ e : Representation.Equiv (Y.A.representation.comp (glTwist c n hc).toMonoidHom)
      Y.A.representation, ∀ x,
        (∀ a ∈ M.parabolic E.Carrier, L.value (e x) a = 0) ↔
        (∀ a ∈ M.parabolic E.Carrier, L.value x a = 0) :=
  L.grouped_equiv_rows c hc hcont R.inner
    (Parabolic.orderedRefinementTensorFactors E D L.shape M R.inner R.index R.size L.blocks)
    (L.firstChart.trans (Parabolic.orderedRefinementTensorInductionEquiv E D L.shape M R.inner
      R.index R.size h L.blocks))
    (fun x => Parabolic.orderedRefinementTensorInductionEquiv_kernel E D L.shape M R.inner
      R.index R.size h L.blocks (L.firstChart x)) hm hg

set_option maxHeartbeats 1400000 in
/-- Scalar rigidity transfers the kernel property to the given operator. -/
theorem kernel_of_grouped (h : R.Ordered) (hm : M.reverse = M)
    (hg : L.GroupedPairing R c hc hcont) (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc) :
    ∀ x, (∀ a ∈ M.parabolic E.Carrier, L.value x a = 0) → L.value (Y.T x) 1 = 0 := by
  have he := L.grouped_equiv R c hc hcont h hm hg
  rw [← hp] at he
  obtain ⟨e,hk⟩ := he
  let f : (action D Y.A).IntertwiningMap (action D Y.A) :=
    ⟨e.toLinearEquiv.toLinearMap.comp Y.T.toLinearMap,fun g => by
      ext x
      change e (Y.T (action D Y.A g x)) = action D Y.A g (e (Y.T x))
      rw [Y.ht]
      exact e.toIntertwiningMap.isIntertwining _ _ g (Y.T x)⟩
  obtain ⟨a,ha⟩ := L.scalar hn f
  intro x hx
  have hax : e (Y.T x) = a • x :=
    congrArg (fun u : (action D Y.A).IntertwiningMap (action D Y.A) => u x) ha
  suffices hz : ∀ g ∈ M.parabolic E.Carrier, L.value (e (Y.T x)) g = 0 from
    (hk _).mp hz 1 (Subgroup.one_mem _)
  intro g hg
  rw [hax]
  have heval : L.value (a • x) g = a • L.value x g := by
    unfold value
    rw [map_smul]
    rfl
  rw [heval,hx g hg,smul_zero]

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
