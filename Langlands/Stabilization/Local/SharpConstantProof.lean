import Langlands.Stabilization.Local.SharpConstant

/-! # Sharp character selection on actual Levi constant terms -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.SharpConstant
open GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open Sharp
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
  {L : SourceLevi G M} (laws : DescentLaws.{0}) {U : System G} {W : System M}

private theorem equivariant (aligned : Aligned L U W) (a b) (rel : Related L a b)
    (f : G.tests.Q) : L.constant laws (U.act a f) = W.act b (L.constant laws f) := by
  apply SourceRestriction.eq_of_eval (L := L.L) M.d laws.separation
  intro p
  obtain ⟨q, k, hg, hm⟩ := aligned a b rel p
  rw [L.eval laws, hg, hm, L.eval laws]

private theorem entry_act (sp : SharpProjectionStatement.{0,0}) (W : System M)
    (b : Points M.α) (e : W.D.E) (y : M.tests.Q) :
    W.entry e (W.act b y) = ((W.P.omegaSharp e).val b : ℂ)⁻¹ • W.entry e y := by
  change W.P.T (W.coord (W.coord.symm (W.A.act b (W.coord y)))) e =
    ((W.P.omegaSharp e).val b : ℂ)⁻¹ • W.P.T (W.coord y) e
  obtain ⟨r, hr⟩ := W.A.onto.hasRightInverse
  rw [LinearEquiv.apply_symm_apply, (sp W.A W.P ⟨r, hr⟩ (W.coord y)).1]

private theorem eigen (sp : SharpProjectionStatement.{0,0}) (U : System G)
    (ξ : Extension G.α G.D.ω) (s : U.A.Representatives) (f : G.tests.Q) (a : Points G.α) :
    U.act a (U.project s ξ f) = (ξ.val a : ℂ)⁻¹ • U.project s ξ f := by
  change U.coord.symm (U.A.act a (U.coord (U.coord.symm (U.A.project s ξ (U.coord f))))) =
    (ξ.val a : ℂ)⁻¹ • U.coord.symm (U.A.project s ξ (U.coord f))
  rw [LinearEquiv.apply_symm_apply, ((sp U.A U.P s (U.coord f)).2.2 ξ).2.2.1 a, map_smul]

private theorem selected (sp : SharpProjectionStatement.{0,0}) (aligned : Aligned L U W)
    (lifts : Lifts L U.A) {ξ : Extension G.α G.D.ω} {χ : Extension M.α M.D.ω}
    (link : Extends L ξ χ) (s : U.A.Representatives) (f : G.tests.Q) (e : W.D.E)
    (he : W.P.omegaSharp e = χ) :
    W.entry e (L.constant laws (U.project s ξ f)) = W.entry e (L.constant laws f) := by
  obtain ⟨t, ht⟩ := lifts.2
  have proj : U.project s ξ f =
      (Fintype.card U.A.Q : ℂ)⁻¹ • ∑ q, (ξ.val (t.val q) : ℂ) • U.act (t.val q) f := by
    unfold System.project
    rw [((sp U.A U.P s (U.coord f)).2.2 ξ).2.1 t]
    simp only [LocalAction.project, map_smul, map_sum]
    rfl
  rw [proj, map_smul, map_smul, map_sum, map_sum]
  have term (q : U.A.Q) :
      W.entry e (L.constant laws ((ξ.val (t.val q) : ℂ) • U.act (t.val q) f)) =
        W.entry e (L.constant laws f) := by
    obtain ⟨b, rel⟩ := ht q
    rw [map_smul, map_smul, equivariant laws aligned _ _ rel,
      entry_act sp W, he, link _ _ rel,
      smul_smul, mul_inv_cancel₀ (χ.val b).ne_zero, one_smul]
  simp only [term, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private theorem rejected (sp : SharpProjectionStatement.{0,0}) (aligned : Aligned L U W)
    (lifts : Lifts L U.A) {ξ : Extension G.α G.D.ω} {χ : Extension M.α M.D.ω}
    (link : Extends L ξ χ) (s : U.A.Representatives) (f : G.tests.Q) (e : W.D.E)
    (he : W.P.omegaSharp e ≠ χ) :
    W.entry e (L.constant laws (U.project s ξ f)) = 0 := by
  by_contra hn
  apply he
  apply Subtype.ext
  apply MonoidHom.ext
  intro b
  obtain ⟨a, rel⟩ := lifts.1 b
  have h := entry_act sp W b e (L.constant laws (U.project s ξ f))
  rw [← equivariant laws aligned _ _ rel, eigen sp, map_smul, map_smul, link _ _ rel] at h
  exact Units.ext (inv_injective (smul_left_injective ℂ hn h.symm))

theorem sharpConstant : Statement := by
  intro sp F _ _ _ _ _ G M L laws U W aligned
  refine ⟨equivariant laws aligned, ?_⟩
  intro lifts ξ χ link s f e
  have h : W.entry e (L.constant laws (U.project s ξ f)) =
      if W.P.omegaSharp e = χ then W.entry e (L.constant laws f) else 0 := by
    split
    · exact selected laws sp aligned lifts link s f e ‹_›
    · exact rejected laws sp aligned lifts link s f e ‹_›
  refine ⟨h, ?_⟩
  intro Y B reads p
  obtain ⟨j, hj⟩ := reads p
  rw [hj, h, hj]
  split
  · rfl
  · exact map_zero _

end Langlands.Stabilization.Local.SharpConstant
