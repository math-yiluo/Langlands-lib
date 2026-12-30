import Langlands.Stabilization.Geometric.LocalWeightedCharacter

/-! # Central translation through the invariant recursion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm CentralTranslation
open Local Local.HeightChart Local.Weighted SourceHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected
open private value_cutoff from Langlands.Stabilization.Local.Weighted.EquivariantProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {G : SourceCentre X}
  {C : SourceCentre M} {L : SourceLevi X M}

/-- A pullback identity of regular orbital values transports each
compact component by the corresponding translated height. -/
theorem pull_component (z : C.Z) (u v : (sourceChart M).almost.Q)
    (he : ∀ p : Regular M.α, (sourceChart M).almost.eval p v =
      (sourceChart M).almost.eval (C.shift z p) u) (y : HeightImage M.α) :
    invariantMap (C.measures z) (sourceComponent M
      (y + (twistedHeight M.α).linear (Additive.ofMul z.val)) u) = sourceComponent M y v := by
  apply (orbitalQuotient M.tests).2
  intro p
  refine (invariant_eval (C.measures z) p _).trans ?_
  refine (sourceComponent_eval _ u (C.shift z p)).trans (Eq.trans ?_
    (sourceComponent_eval y v p).symm)
  have ht : (sourceChart M).ht (C.shift z p) = (sourceChart M).ht p +
      (twistedHeight M.α).linear (Additive.ofMul z.val) :=
    height_mul_left (twistedHeight M.α) z.val p.val
  rw [ht, he p]
  by_cases h : (sourceChart M).ht p = y <;> simp [point, h]

/-- Two finite-component functionals related by translation on compact
tests give equal values on almost compact classes related by pullback. -/
theorem translate_finite (z : C.Z) {D E : Dist (sourceChart M).almost}
    (hd : FiniteComponents (sourceChart M) D) (he : FiniteComponents (sourceChart M) E)
    (compact : ∀ w : M.tests.Q, E (sourceOfCompact M w) =
      D (sourceOfCompact M (invariantMap (C.measures z) w)))
    (u v : (sourceChart M).almost.Q)
    (hv : ∀ p : Regular M.α, (sourceChart M).almost.eval p v =
      (sourceChart M).almost.eval (C.shift z p) u) :
    E u = D v := by
  obtain ⟨S,hs⟩ := hd
  obtain ⟨T,ht⟩ := he
  let b := (twistedHeight M.α).linear (Additive.ofMul z.val)
  let R := S ∪ T.image (fun y => y - b)
  let U := R.image (fun y => y + b)
  have hu : T ⊆ U := fun y hy => Finset.mem_image.mpr
    ⟨y - b, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy), sub_add_cancel _ _⟩
  have h₁ := value_cutoff (O := sourceChart M) (U := E) (S := U)
    (fun w hw => ht w fun y hy => hw y (hu hy)) u
  have h₂ := value_cutoff (O := sourceChart M) (U := D) (S := R)
    (fun w hw => hs w fun y hy => hw y (Finset.mem_union_left _ hy)) v
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine (compact (∑ y ∈ U, sourceComponent M y u)).trans ?_
  apply congrArg (fun w => D (sourceOfCompact M w))
  rw [map_sum, Finset.sum_image (fun i _ j _ h => add_right_cancel h)]
  exact Finset.sum_congr rfl (fun y _ => pull_component z u v hv y)

namespace Inclusion

variable [CharZero F] {e : Inclusion G C L} {a : InvariantInputs L}

/-- A recursive presentation with the leading translations, the
pullback of each proper Levi test and the agreement of the lower
functional with that Levi's invariant integral on compact classes. -/
inductive TranslationTree {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {C : SourceCentre M} :
    ∀ {X : SourceSpace F} {G : SourceCentre X} {L : SourceLevi X M},
      Inclusion G C L → InvariantInputs L → Prop
  | node {X : SourceSpace F} {G : SourceCentre X} {L : SourceLevi X M}
      {e : Inclusion G C L} {a : InvariantInputs L}
      (leading : ∀ (z : C.Z) (d d' : sourceGeom M),
        d'.val = (invariantMap (C.measures z)).dualMap d.val → ∀ f : X.tests.Test,
        a.J d' f = a.J d (CentralTranslation.source X (G.pointOf (e.lift z)) f))
      (B : ∀ l, SourceCentre (a.levis l).Y)
      (j : ∀ l, Inclusion (B l) C (a.levis l).lower)
      (b : ∀ l, InvariantInputs (a.levis l).lower)
      (restriction : ∀ l d w, a.lower l d (sourceOfCompact (a.levis l).Y w) =
        (b l).integral d.val w)
      (pull : ∀ l (z : C.Z) (f : X.tests.Test) (p : Regular (a.levis l).Y.α),
        (sourceChart (a.levis l).Y).almost.eval p
          (a.φ l (CentralTranslation.source X (G.pointOf (e.lift z)) f)) =
        (sourceChart (a.levis l).Y).almost.eval ((B l).shift ((j l).lift z) p) (a.φ l f))
      (sub : ∀ l, TranslationTree (j l) (b l)) :
      TranslationTree e a

theorem TranslationTree.recursion (t : TranslationTree e a) : e.RecursionTranslation a := by
  induction t with
  | @node X G L e a leading B j b restriction pull sub ih =>
    refine ⟨leading, ?_⟩
    intro z d d' hd l f
    refine translate_finite ((j l).lift z) (a.components l d) (a.components l d')
      ?_ _ _ (pull l z f)
    intro w
    exact (restriction l d' w).trans (((ih l).translates z d d' hd w).trans
      (restriction l d _).symm)

omit [CharZero F] in
/-- For the trivial subgroup, no translation hypotheses on any
weighted integral or its lower terms are needed. -/
theorem RecursionTranslation.trivial (e : Inclusion G C L) (a : InvariantInputs L)
    (hc : C.Z = ⊥) : e.RecursionTranslation a := by
  have hz (z : C.Z) : z.val = 1 := hc.le z.property
  have ht (z : C.Z) (f : X.tests.Test) :
      CentralTranslation.source X (G.pointOf (e.lift z)) f = f := by
    apply Subtype.ext
    funext x
    exact congrArg (fun p => (f : HarmonicAnalysis.SchwartzBruhat (rationalPoints X.G)).val p)
      (show (e.lift z).val * x = x by rw [e.val, hz, map_one, one_mul])
  have hd (z : C.Z) (d d' : sourceGeom M)
      (h : d'.val = (invariantMap (C.measures z)).dualMap d.val) : d' = d := by
    apply Subtype.ext
    rw [h]
    apply LinearMap.ext
    intro u
    apply congrArg d.val
    apply (orbitalQuotient M.tests).2
    intro p
    exact (invariant_eval (C.measures z) p u).trans (congrArg (fun i => M.tests.eval i u)
      (Subtype.ext (show z.val * p.val = p.val by rw [hz, one_mul])))
  constructor
  · intro z d d' h f
    rw [hd z d d' h, ht]
  · intro z d d' h l f
    rw [hd z d d' h, ht]

end Inclusion

end Langlands.Stabilization.Geometric.SourceCentre
