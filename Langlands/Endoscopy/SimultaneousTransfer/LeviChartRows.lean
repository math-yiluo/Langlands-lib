import Langlands.Endoscopy.SimultaneousTransfer.LeviCosets
import Langlands.Endoscopy.SimultaneousTransfer.EllipticTransition

/-! # Levi comparisons from complete charts and the action on elliptic data -/
noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace SourceSpace
variable {X V : SourceSpace F}

/-- The same source test space listed in two families. -/
def relabel (h : X = V) : X.tests.Q ≃ₗ[ℂ] V.tests.Q :=
  h ▸ LinearEquiv.refl ℂ X.tests.Q

omit [CharZero F] in
theorem relabel_elliptic (h : X = V) (x : X.tests.Q) :
    x ∈ X.elliptic ↔ relabel h x ∈ V.elliptic := by
  cases h
  rfl

end SourceSpace

namespace LocalFamily.Transitions
variable {Z : LocalFamily.{u,w} F} (D : Z.Transitions.{u,v,w})
  (p : Z.Proper) (M : LocalFamily.{u,w} F)

/-- The action on elliptic labels in a Levi, with a distinguished point per
pair label. Each stabilizer element is realized by a pair automorphism. -/
structure EllipticOrbits where
  act : (Z.sourceLevi p).Weyl →* Equiv.Perm M.Ell
  orbit : M.Ell → Z.pairFiber p
  base : Z.pairFiber p → M.Ell
  section_eq : ∀ i, orbit (base i) = i
  constant : ∀ w e, orbit (act w e) = orbit e
  rep : M.Ell → (Z.sourceLevi p).Weyl
  move : ∀ e, act (rep e) e = base (orbit e)
  lift : ∀ (i : Z.pairFiber p) w, act w (base i) = base i →
    ∃ (g : (D.lower p i.val i.property).R) (n : (Z.sourceLevi p).rationalNormalizer),
      (D.lower p i.val i.property).action.source g = (Z.sourceLevi p).normalizerIso n ∧
      QuotientGroup.mk n = w

variable {D p M}

/-- With transporters directed to the base point it is the right cosets
of the Weyl image which are covered. -/
theorem EllipticOrbits.cosets (O : D.EllipticOrbits p M) (i : Z.pairFiber p)
    (w : (Z.sourceLevi p).Weyl) :
    ∃ e, O.orbit e = i ∧ w * (O.rep e)⁻¹ ∈ (D.lowerWeyl p i.val i.property).range := by
  let e := O.act w⁻¹ (O.base i)
  have he : O.orbit e = i := (O.constant _ _).trans (O.section_eq i)
  have h : O.act (O.rep e) e = O.base i := (O.move e).trans (congrArg O.base he)
  have h' : O.act (w * (O.rep e)⁻¹) (O.base i) = O.base i := by
    calc
      _ = O.act (w * (O.rep e)⁻¹) (O.act (O.rep e) e) := congrArg _ h.symm
      _ = O.act w e := by rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]
      _ = _ := by
        unfold e
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
  obtain ⟨g, n, hg, hn⟩ := O.lift i _ h'
  exact ⟨e, he, g, ((D.lower _ _ _).weyl_of_source _ (D.lifts p i.val i.property) hg).trans hn⟩

variable (D) (laws : RowLaws.{u}) (coh : Z.X.D.Coherent) (A : D.family.LeviTowers) (p M)

local notation "d" => laws.toDescentLaws

/-- Input comparisons on individual rows and test functions. The deeper
stable charts are required to cover the noncentral fixed cocharacters. -/
structure LeviChartRows where
  same : Z.M p = M.X
  cover : M.X.LeviCover M.M M.sourceLevi
  orbits : D.EllipticOrbits p M
  change : ∀ e, (M.upper e).Change (Z.Y (orbits.orbit e).val)
  complete : ∀ i : Z.pairFiber p, (Z.Y i.val).Covers (A.target i.val) (A.stable i.val)
  relevant : ∀ e r, (M.targetLevi e r).W.down.IsProper
  irrelevant : ∀ e r, (M.other e r).W.down.IsProper
  respects : ∀ e, (change e).Respects (M.sym (M.top e)) (D.sym (orbits.orbit e).val)
  identify : ∀ e, (M.main e).rows.Identification
    (Z.lower p (orbits.orbit e).val (orbits.orbit e).property).rows
    ((SourceSpace.relabel same).symm.trans ((Z.sourceLevi p).weylAction coh (orbits.rep e)))
    ((change e).equiv laws.toDescentLaws)

namespace LeviChartRows
variable {D laws coh A p M} (B : D.LeviChartRows p M laws coh A)
  (ss : LeviSemisimpleDescentStatement.{u}) (C : A.SourceCharts) (hp : p ∈ A.reps)
  (cm : M.X.D.Coherent)

include ss C hp cm in
theorem kernel_iff (x : (Z.M p).tests.Q) :
    x ∈ A.jointKernel p d ↔ SourceSpace.relabel B.same x ∈ (M.diagram d).cuspidal := by
  have cp : (Z.M p).D.Coherent := B.same.symm ▸ cm
  rw [C.jointKernel_eq ss laws hp cp, cuspidal_eq_elliptic ss laws B.cover cm]
  exact SourceSpace.relabel_elliptic B.same x

include ss in
private theorem preserves (T : Z.LeviTowers) (src : T.SourceCharts) (hr : p ∈ T.reps)
    {s : (Z.M p).tests.Q ≃ₗ[ℂ] M.X.tests.Q}
    (he : ∀ x, x ∈ T.jointKernel p d ↔ s x ∈ (M.diagram d).cuspidal)
    (w : (Z.sourceLevi p).Weyl) (x : M.X.tests.Q) (hx : x ∈ (M.diagram d).cuspidal) :
    weylOn coh p M s w x ∈ (M.diagram d).cuspidal := by
  change s ((Z.sourceLevi p).weylAction coh w (s.symm x)) ∈ (M.diagram d).cuspidal
  have hk : s.symm x ∈ T.jointKernel p d := by
    apply (he _).mpr
    rw [s.apply_symm_apply]
    exact hx
  exact (he _).mp (src.weyl_preserves (p := p) coh d ss hr w (x := s.symm x) hk)

/-- Assemble the coset comparison. Neither cuspidality of a transported
stable class nor Weyl stability of the source kernel is input data. -/
def cosets : D.LeviCosets laws coh (A.chartGrading coh d) p M where
  source := SourceSpace.relabel B.same
  preserve := preserves (Z := D.family) (p := p) (M := M) (coh := coh) (laws := laws)
    (s := SourceSpace.relabel B.same) ss A C hp (B.kernel_iff ss C hp cm)
  invariant x := (A.mem_chartCusp p coh d x).trans (and_congr (B.kernel_iff ss C hp cm x) Iff.rfl)
  orbit := B.orbits.orbit
  rep := B.orbits.rep
  cosets := B.orbits.cosets
  align e := (B.change e).equiv d
  stable := by
    intro e y hy
    refine ⟨(B.change e).pullback_cuspidal d (B.relevant e) (B.irrelevant e) ?_,
      (B.change e).pullback_fixed d (B.respects e) hy.2⟩
    exact (B.complete (B.orbits.orbit e)).le_elliptic ss d hy.1
  identify := B.identify

end LeviChartRows
end LocalFamily.Transitions
end Langlands.Endoscopy.SimultaneousTransfer
