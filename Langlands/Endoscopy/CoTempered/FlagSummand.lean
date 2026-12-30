import Langlands.Endoscopy.CoTempered.FlagSorted
import Langlands.Endoscopy.CoTempered.FlagCutoff
import Langlands.Endoscopy.CoTempered.SelectedApplicationProof

/-! # The selected summand for a continued reordering -/

noncomputable section
open CategoryTheory MeasureTheory
open scoped Classical
namespace Langlands.Endoscopy.CoTempered
open Aubert.General GenericIntertwining
universe u g r i o
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false

open private adjoint_subquotient jacquet_count split_count largest transfer
  flags_geometry simple_nontrivial from
  Langlands.Endoscopy.CoTempered.SelectedApplicationProof

namespace StarMaps
variable {D : StarData.{u,g,max g r,i,o}} (M : StarMaps D) (C : MainDiagram.Column M.P₂ D.I)

/-- The multiplicity argument needs only the splitting and a nonzero
restriction of the continued map. -/
theorem image_of_split (Q : Parabolic D.G) (B : Subgroup D.G)
    (hJac : M.JacquetData Q B) (hcompact : Jacquet.Localization.IsLimitOfCompactSubgroups B)
    (s : M.P₂.act.IntertwiningMap D.std.act) (hs : Function.LeftInverse s M.into)
    (hnz : ∃ v, C.reorder (M.into v) ≠ 0)
    (hmatch : HaveSameJordanHolderFactors (Rep.of M.P₂.act) (Rep.of C.P₁.act)) :
    M.SelectedImageInputs C := by
  let := D.nonarchimedean
  obtain ⟨_, P', op, hB, T, hT, ⟨e⟩, ⟨adj⟩, hpieces⟩ := hJac
  let J := jacquetFunctor.{g,max g r} op hB
  have hπ : Representation.IsIrreducible D.π.representation :=
    (D.ambient.packet.label D.ambient.occ).val.exists_eq.choose_spec.choose
  obtain ⟨q, hq, _⟩ := D.head
  have ht : T.IsSubquotient (J.obj D.π) :=
    adjoint_subquotient adj hT hπ (q.comp e.toIntertwiningMap)
      (hq.comp e.toLinearEquiv.surjective)
  have hsub : D.π.IsSubquotient M.smoothTop :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom (q.comp s), hq.comp hs.surjective⟩
  have hlen : M.smoothTop.HasFiniteLength := by
    obtain ⟨n, t, _, ht, _⟩ := hmatch
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
      (A := M.smoothTop.obj) (n := n) ⟨t, ht⟩
  have hcount := (SmoothRep.multiplicity_one_of_exactImage J
    (jacquetFunctor_mapsShortExactIntertwiners op hB hcompact) hlen hπ hsub hT ht
    (jacquet_count hT hpieces)).1
  obtain ⟨hstd, hcompl⟩ := split_count (A := Rep.of D.std.act) (P := M.smoothTop.obj)
    (T := D.π.obj) M.into s hs q hq hπ hcount
  exact ⟨largest D hstd, hnz, hstd, hcompl, transfer hmatch⟩

end StarMaps

namespace MainDiagram.SortedModel.Refined.Charts
open Induction Induction.BinaryTensor Mixed
variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  [SecondCountableTopology X.G] {A : SortedModel X} {Q : Parabolic X.G}
  {C : A.Refined Q} {U : OpenSubgroup X.G}
  {b : ℕ+} {k : ℕ} {P R : Series.{g,max g r,0} (Parameters b k) U}
  {e : Fin k → ℝ} {w : Lift P.D P.D} (Z : Charts C (P.onLine e) w)
local notation "m₀" => exponents b e 0

/-- The prescribed standard module inside the fine induction. -/
def inclusion : X.std.act.IntertwiningMap (P.induced m₀).act :=
  Z.fine.symm.toIntertwiningMap.comp (C.source.toIntertwiningMap.comp A.into)

theorem inclusion_injective : Function.Injective Z.inclusion :=
  Z.fine.symm.injective.comp (C.source.injective.comp A.leftInverse.injective)

theorem value (f : C.I.obj C.T) (x : X.G) :
    Z.leftValue ((Z.inclusion (C.standard f)).1.1 x) = (SmoothRep.hom C.j (f.1.1 x)).1.1 1 := by
  have h := (P.onLine e).atValue_eval Z.same (π := C.π) Z.source (Z.inclusion (C.standard f)) x
  refine h.symm.trans ?_
  change (Z.fine (Z.fine.symm (C.source (A.into (C.standard f))))).1.1 x = _
  rw [Representation.Equiv.apply_symm_apply, ← C.S.slice_one C.π _ x]
  change (C.S.expand C.π (C.source (A.into (C.standard f)))).1.1 x |>.1.1 1 = _
  rw [C.expand_source]
  rfl

theorem cuts : P.Cutoffs m₀ Q.P (Set.range Z.inclusion) := by
  constructor
  · have hπ : Representation.IsIrreducible X.π.representation :=
      (X.ambient.packet.label X.ambient.occ).val.exists_eq.choose_spec.choose
    let := simple_nontrivial (A := X.π.obj) hπ
    obtain ⟨q,hq,_⟩ := X.head
    obtain ⟨y,hy⟩ := exists_ne (0 : X.π)
    obtain ⟨f,rfl⟩ := hq y
    have hf : Z.inclusion f ≠ 0 := fun h => hy (by
      rw [Z.inclusion_injective (h.trans (map_zero Z.inclusion).symm), map_zero])
    obtain ⟨x,hx⟩ := exists_smoothInduced_eval_ne_zero _ _ hf
    refine ⟨_, Set.mem_range_self (X.std.act x f), ?_⟩
    have ht : Z.inclusion (X.std.act x f) = (P.induced m₀).act x (Z.inclusion f) :=
      LinearMap.congr_fun (Z.inclusion.isIntertwining' x) f
    rw [ht]
    change (Z.inclusion f).1.1 (1 * x) ≠ 0
    rw [one_mul]
    exact hx
  · rintro _ ⟨v,rfl⟩ K hc ho
    obtain ⟨f,rfl⟩ := C.standard.toLinearEquiv.surjective v
    let σ := inducingRepresentation C.O.split C.O.closedRadical C.T
    let g : C.I.obj C.T := smoothQuotientCutoff Q.P σ K hc ho f
    refine ⟨_, Set.mem_range_self (C.standard g), fun x => ?_⟩
    have hg : g.1.1 x = if quotientMap Q.P x ∈ K then f.1.1 x else 0 :=
      eval_smoothQuotientCutoff Q.P σ K hc ho f x
    apply Z.leftValue.injective
    rw [Z.value, hg]
    split
    · exact (Z.value f x).symm
    · exact (congrArg (fun v : C.S.inside C.π => v.1.1 1)
        (map_zero (SmoothRep.hom C.j))).trans (map_zero Z.leftValue).symm

end MainDiagram.SortedModel.Refined.Charts

namespace MainDiagram.Mixed.IntegralDiagram
variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  [SecondCountableTopology X.G] {A : SortedModel X} {Q : Parabolic X.G}
  {C : A.Refined Q} {U : OpenSubgroup X.G} {b : ℕ+} {k : ℕ}
  (Y : IntegralDiagram.{g,max g r} b k U) (e : Fin k → ℝ)
  (Z : SortedModel.Refined.Charts C (Y.P₂.onLine e) Y.w₂)
  [MeasurableSpace Y.reorder.change.w.domain] [BorelSpace Y.reorder.change.w.domain]
local notation "m₀" => exponents b e 0
local notation "w₀" => Y.reorder.change.w

/-- The open cell only involves the two flags for the reordering and
the coarse parabolic. It does not depend on the packet extension. -/
theorem selected_nonzero (B : Subgroup X.G)
    (op : _root_.Topology.IsOpenEmbedding (fun z : Q.P × B => (z.1 : X.G) * (z.2 : X.G)))
    (reps : ∀ y : Y.P₁.D.N, ∃ z : Y.P₁.D.N,
      (Quotient.mk _ z : (w₀).domain) = Quotient.mk _ y ∧ (w₀).rep⁻¹ * z.val * (w₀).rep ∈ B)
    (vol : ∀ z z', (Y.reorder.J z).measure = (Y.reorder.J z').measure)
    (hk : (w₀).rep ∈ U)
    (id : ∀ p (v : Y.P₂.A), Y.reorder.change.identify p v = Y.reorder.change.identify m₀ v)
    (reg : Y.upper.Presentations e) (unit : Y.reorder.UnitAt m₀) :
    ∃ v, Y.reorder.arrow m₀ (Z.inclusion v) ≠ 0 := by
  have hr : Y.P₂.D.N ≤ Q.P := by
    rw [show Y.P₂.D = C.F from Z.same]
    exact C.S.split.unipotent_le.trans C.S.parabolic_le
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Y.reorder.nonzero_on Q.P B hr C.closed op reps Z.cuts vol hk id
    reg.entire reg.nonzero reg.five.1 unit
  exact ⟨v,hv⟩

variable (J : Y.upper.Images e) (T : A.Decomposition)
  (paired : X.I.act.IntertwiningMap X.I.act) (img : X.I.act.Equiv (J.I.induced 0).act)
local notation "col" => C.column J.diagram Z.fine img
local notation "maps₀" => T.maps (col) paired

/-- Obtain the full selected image inputs for the actual column of the
two long factorizations, with a continued left reordering. -/
theorem selected_inputs (B : Subgroup X.G)
    (flags : ReorderingFlags.{u,g} (w₀) Q.P B)
    (vol : ∀ z z', (Y.reorder.J z).measure = (Y.reorder.J z').measure)
    (hk : (w₀).rep ∈ U)
    (id : ∀ p (v : Y.P₂.A), Y.reorder.change.identify p v = Y.reorder.change.identify m₀ v)
    (reg : Y.upper.Presentations e) (unit : Y.reorder.UnitAt m₀)
    (jac : (maps₀).JacquetData Q B)
    (factors : HaveSameJordanHolderFactors (Rep.of A.P₂.act) (Rep.of (col).P₁.act)) :
    (maps₀).SelectedImageInputs (col) := by
  obtain ⟨_,_,hc,ho,hr⟩ := flags_geometry flags
  have hz := Y.selected_nonzero e Z B ho (flagRepresentatives (w₀) B hr) vol hk id reg unit
  exact (maps₀).image_of_split (col) Q B jac hc A.out A.leftInverse hz factors

end MainDiagram.Mixed.IntegralDiagram
end Langlands.Endoscopy.CoTempered
