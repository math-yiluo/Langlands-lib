import Langlands.Endoscopy.GeometricTransfer.KColumnConjugacy

/-! # Recovering regular orbital integrals by evaluations on the extended family -/

noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer KOrbital
open scoped RealStable

variable {K : MW.KSpace} {C : Data K} (Z : KDiagram C)

/-- Read the stable evaluations through all occurrences, including proper pairs. -/
def rowSpan : Submodule ℂ (Z.EllipticTests →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {f | ∃ (i : Z.diagram.Plus) (a : Z.diagram.Occurrence i)
    (q : (Z.stable i).orbital.tests.Index),
    f = ((Z.stable i).orbital.tests.eval q).comp (Z.occurrenceMap a).toLinearMap}

variable {Z} {R : ∀ e i, (C i).Rows (Z.upper e).E} {G : Layers Z.diagram}
  {L : ∀ e, I C →L[ℂ] (Z.upper e).SI}

/-- The rows for a given column may use different pair representatives.
Each change has a nonzero multiplier and fixes the ambient constant term. -/
def ParabolicRows.ReadsLevi (A : Z.ParabolicRows G R) (D : Z.SourceRows) (p : Z.Proper)
    (M : KDiagram (Z.components p)) (S : ∀ e i, (Z.components p i).Rows (M.upper e).E)
    (δ : M.RegularRow S) : Prop :=
  ∃ (i : G.Fiber p) (_ : Z.diagram.Occurrence i.val)
    (d : ((Z.leviDiagram G p).rows (A.lower p) i).regular)
    (g : I (Z.components p) ≃ₗ[ℂ] I (Z.components p)) (b : ℂ),
    b ≠ 0 ∧ DenseColumns (Z.components p) (D.compatible p g) ∧
    M.ColumnChange (Z.leviDiagram G p) S (A.lower p) δ ⟨i, d⟩ g.toLinearMap b

variable {A : Z.ParabolicRows G R} {D : Z.SourceRows} {p : Z.Proper}
  {M : KDiagram (Z.components p)} {S : ∀ e i, (Z.components p i).Rows (M.upper e).E}
  {δ : M.RegularRow S} {l : ∀ e, I (Z.components p) →ₗ[ℂ] (M.upper e).SI}
  (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap)

include ht in
theorem ParabolicRows.ReadsLevi.formula (h : A.ReadsLevi D p M S δ)
    (hl : ∀ e, (M.rows S e).IsTransfer (l e)) :
    ∃ f ∈ Z.rowSpan, ∀ x, (M.upper δ.1).orbital.tests.eval δ.2.val (l δ.1 (Z.constant p x)) =
      f (Z.tests L x) := by
  obtain ⟨i, a, d, g, b, hb, hd, hc⟩ := h
  let f := ((Z.stable i.val).orbital.tests.eval d.val).comp (Z.occurrenceMap a).toLinearMap
  have hf : f ∈ Z.rowSpan := Submodule.subset_span ⟨i.val, a, d.val, rfl⟩
  refine ⟨b⁻¹ • f, Z.rowSpan.smul_mem _ hf, fun x => ?_⟩
  have he := hc.apply (hl δ.1) (A.lowerTransfer p i) (Z.constant p x)
  change (Z.stable i.val).orbital.tests.eval d.val
    (G.transfer p i.val i.property (g (Z.constant p x))) = _ at he
  rw [SourceRows.fixed hd x, ← A.levi ht a p i.property x] at he
  change _ = b⁻¹ * (Z.stable i.val).orbital.tests.eval d.val (Z.occurrenceMap a (Z.tests L x))
  rw [he, inv_mul_cancel_left₀ hb]

/-- The constant term on a proper Levi can be replaced by the identity
in the ambient case. -/
theorem HasMatrixRows.formula {J U : Type} [Fintype J] {K' : MW.KSpace} {C' : Data K'}
    {M : KDiagram C'} {S : ∀ e i, (C' i).Rows (M.upper e).E}
    {δ : J → M.RegularRow S} {q : Column K'} (h : M.HasMatrixRows S δ q)
    {l : ∀ e, I C' →ₗ[ℂ] (M.upper e).SI} (hl : ∀ e, (M.rows S e).IsTransfer (l e))
    (a : U → I C') (y : U → Z.EllipticTests)
    (read : ∀ j, ∃ f ∈ Z.rowSpan, ∀ x, (M.upper (δ j).1).orbital.tests.eval (δ j).2.val
      (l (δ j).1 (a x)) = f (y x)) :
    ∃ f ∈ Z.rowSpan, ∀ x, (KOrbital.invariant C').tests.eval q (a x) = f (y x) := by
  choose f hf he using read
  obtain ⟨w, _, hw⟩ := h.inverse q.1
  refine ⟨∑ j, w j • f j, Submodule.sum_mem _ (fun j _ => Z.rowSpan.smul_mem _ (hf j)), ?_⟩
  intro x
  rw [hw l hl, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (he j x)

/-- A column forced to vanish by the character or accessible by matrix
inversion, directly or on a suitable proper Levi. -/
def ParabolicRows.detectable (A : Z.ParabolicRows G R) (D : Z.SourceRows) : Set (Column K) :=
  {q | ¬allowed C q ∨ ∃ (r : Column K) (b : ℂ),
    (∀ x, (KOrbital.invariant C).tests.eval q x = b * (KOrbital.invariant C).tests.eval r x) ∧
    ((∃ (J : Type) (_ : Fintype J) (δ : J → Z.RegularRow R), Z.HasMatrixRows R δ r) ∨
     ∃ (p : Z.Proper) (z : D.Pair p) (M : KDiagram (Z.components p))
       (S : ∀ e i, (Z.components p i).Rows (M.upper e).E)
       (l : ∀ e, I (Z.components p) →ₗ[ℂ] (M.upper e).SI)
       (J : Type) (_ : Fintype J) (δ : J → M.RegularRow S),
       r = z.val.1 ∧ (∀ e, (M.rows S e).IsTransfer (l e)) ∧
       M.HasMatrixRows S δ z.val.2 ∧ ∀ j, A.ReadsLevi D p M S (δ j))}

include ht in
theorem ParabolicRows.formula {q : Column K} (hq : q ∈ A.detectable D) :
    ∃ f ∈ Z.rowSpan, ∀ x, (KOrbital.invariant C).tests.eval q x = f (Z.tests L x) := by
  rcases hq with hn | ⟨r, b, h, hr⟩
  · exact ⟨0, Z.rowSpan.zero_mem, eval_zero C hn⟩
  suffices ∃ f ∈ Z.rowSpan, ∀ x, (KOrbital.invariant C).tests.eval r x = f (Z.tests L x) by
    obtain ⟨f, hf, he⟩ := this
    exact ⟨b • f, Z.rowSpan.smul_mem _ hf, fun x => (h x).trans (congrArg (b * ·) (he x))⟩
  rcases hr with ⟨J, inst, δ, hm⟩ | ⟨p, z, M, S, l, J, inst, δ, rfl, hl, hm, read⟩
  · refine hm.formula (l := fun e => (L e).toLinearMap) ht id (Z.tests L) ?_
    intro j
    let a : Z.diagram.Occurrence (Z.top (δ j).1) := .top (δ j).1
    exact ⟨_, Submodule.subset_span ⟨_, a, (δ j).2.val, rfl⟩, fun _ => rfl⟩
  · obtain ⟨f, hf, he⟩ := hm.formula hl (Z.constant p) (Z.tests L)
      (fun j => (read j).formula ht hl)
    exact ⟨f, hf, fun x => (D.eval p z x).symm.trans (he x)⟩

include ht in
theorem ParabolicRows.injective_of_dense (hc : ClosedZeros C) (hd : DenseColumns C (A.detectable D)) :
    Function.Injective (Z.tests L) ∧ Function.Injective (Z.measuredTests L) := by
  have hi : Function.Injective (Z.tests L) := by
    intro x y he
    apply KOrbital.eq_of_dense C hc hd
    intro q hq
    obtain ⟨f, _, hf⟩ := ParabolicRows.formula ht hq
    rw [hf x, hf y, he]
  refine ⟨hi, fun x y h => (testCoord C (I C)).injective (hi ?_)⟩
  rw [← Z.measured_coord, ← Z.measured_coord, h]

end Langlands.Endoscopy.GeometricTransfer.KDiagram
