import Langlands.Endoscopy.SimultaneousTransfer.AnalyticReduction
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

namespace Matching
variable {A B C E : Tests.{u,v}} (m : Matching A B) (n : Matching C E)

/-- An identification for which the restriction formula applies to every
regular row on the receiving side. -/
def FullRestriction (c : A.Q ≃ₗ[ℂ] C.Q) (r : B.Q ≃ₗ[ℂ] E.Q) : Prop :=
  ∀ k : n.regular, ∃ (j : m.regular) (b : ℂ) (w : A.Index → C.Index →₀ ℂ),
    (∀ y, E.eval k.val (r y) = b * B.eval j.val y) ∧
    (∀ i ∈ (m.coeff j).support, ∀ x,
      A.eval i x = Finsupp.linearCombination ℂ C.eval (w i) (c x)) ∧
    n.coeff k = b • Finsupp.linearCombination ℂ w (m.coeff j)

variable {m n} {c : A.Q ≃ₗ[ℂ] C.Q} {r : B.Q ≃ₗ[ℂ] E.Q}

theorem FullRestriction.restricts (h : m.FullRestriction n c r) (hd : n.Determines) :
    m.Restricts n c.toLinearMap r.toLinearMap :=
  ⟨Set.univ, fun _ _ he => hd.eq_of_eval_eq (fun k => he k (Set.mem_univ _)), fun k _ => h k⟩

theorem FullRestriction.matches (h : m.FullRestriction n c r)
    {T : A.Q →ₗ[ℂ] B.Q} (ht : m.IsTransfer T) : n.ExistsMatches := by
  intro f
  let x := c.symm (C.classOf f)
  obtain ⟨g, hg⟩ := E.kernel.mkQ_surjective (r (T x))
  change E.classOf g = _ at hg
  refine ⟨g, fun k => ?_⟩
  change E.eval k.val (E.classOf g) = _
  obtain ⟨j, b, w, hr, hw, hn⟩ := h k
  rw [hg, hr, ht.eval_apply, row, hn, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finsupp.linearCombination_linearCombination]
  congr 1
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hw i hi x, show c x = C.classOf f from
    c.apply_symm_apply _]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

end Matching

namespace LocalFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)

abbrev pairFiber (p : Z.Proper) := { i // Z.label i = some p }

def relabel {p : Z.Proper} {i j : Z.pairFiber p} (h : i = j) :
    (Z.Y i.val).tests.Q ≃ₗ[ℂ] (Z.Y j.val).tests.Q :=
  h ▸ LinearEquiv.refl ℂ (Z.Y i.val).tests.Q

/-- Identification of the elliptic data on a representative Levi with the
ambient pair coordinates, expressed before constructing a lower transfer. -/
structure LeviRows (d : DescentLaws.{u}) (A : Z.Grading) (p : Z.Proper)
    (M : LocalFamily.{u,w} F) where
  source : (Z.M p).tests.Q ≃ₗ[ℂ] M.X.tests.Q
  W : Subgroup (M.X.tests.Q ≃ₗ[ℂ] M.X.tests.Q)
  preserve : ∀ g ∈ W, ∀ x ∈ (M.diagram d).cuspidal, g x ∈ (M.diagram d).cuspidal
  invariant : ∀ x, x ∈ A.cusp p ↔ source x ∈ (M.diagram d).cuspidal ∧
    ∀ g ∈ W, g (source x) = source x
  orbit : M.Ell → Z.pairFiber p
  covers : Function.Surjective orbit
  align : ∀ e, (M.upper e).tests.Q ≃ₗ[ℂ] (Z.Y (orbit e).val).tests.Q
  stable : ∀ e y, y ∈ A.stableCusp (orbit e).val ⊓ (Z.diagram d).fixed (orbit e).val →
    (align e).symm y ∈ (M.diagram d).stableCuspidal e ⊓ (M.diagram d).fixed (M.top e)
  compare : ∀ e, ∃ g ∈ W, (M.main e).rows.FullRestriction
    (Z.lower p (orbit e).val (orbit e).property).rows (g.trans source.symm) (align e)
  permute : ∀ g ∈ W, ∀ e, ∃ e', ∃ h : orbit e' = orbit e, ∃ a ∈ (Z.diagram d).aut (orbit e).val,
    (M.main e').rows.Restricts (M.main e).rows g.toLinearMap
      ((((align e').trans (Z.relabel h)).trans a).trans (align e).symm).toLinearMap

namespace LeviRows
variable {Z} {d : DescentLaws.{u}} {A : Z.Grading} {p : Z.Proper} {M : LocalFamily.{u,w} F}
  (L : Z.LeviRows d A p M) (top : M.TopExists)

include L top in
theorem lower (i : Z.pairFiber p) : (Z.lower p i.val i.property).rows.ExistsMatches := by
  obtain ⟨e, rfl⟩ := L.covers i
  obtain ⟨g, hg, h⟩ := L.compare e
  exact h.matches ((M.main e).isTransfer d (top e))

private theorem relabel_eq (low : Z.LowerExists) {i j : Z.pairFiber p} (h : i = j)
    (y : (Z.Y i.val).tests.Q) :
    Z.relabel h y = (Z.layers d A low).transport p (i := i) (k := j) h y := by
  cases h
  rfl

def action (low : Z.LowerExists) :
    (Z.layers d A low).LeviAction p (M.diagram d) (M.transfer d top) where
  source := L.source
  W := L.W
  preserve := L.preserve
  invariant := L.invariant
  orbit := L.orbit
  covers := L.covers
  align := L.align
  stable := L.stable
  compare := by
    intro e
    obtain ⟨g, hg, h⟩ := L.compare e
    let i := L.orbit e
    let B := Z.lower p i.val i.property
    have ht := rowRestriction.1 _ _ _ _ _ _ _ _ (h.restricts (B.determines d)) _ _
      ((M.main e).isTransfer d (top e)) (B.isTransfer d (low p i.val i.property))
    exact ⟨g, hg, fun x => LinearMap.congr_fun ht (L.source x)⟩
  equivariant := by
    intro g hg e
    obtain ⟨e', h, a, ha, hr⟩ := L.permute g hg e
    have ht := rowRestriction.1 _ _ _ _ _ _ _ _ hr _ _ ((M.main e').isTransfer d (top e'))
      ((M.main e).isTransfer d (top e))
    refine ⟨e', h, a, ha, fun x => ?_⟩
    have he : (L.align e).symm (a (Z.relabel h (L.align e' (M.transfer d top x e')))) =
        M.transfer d top (g x) e := LinearMap.congr_fun ht x
    rw [← he]
    exact ((L.align e).apply_symm_apply _).trans
      (congrArg a (relabel_eq (d := d) (A := A) low h _))

end LeviRows
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
