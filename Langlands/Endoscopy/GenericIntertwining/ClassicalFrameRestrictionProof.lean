import Langlands.Endoscopy.GenericIntertwining.ClassicalFrameRestriction

/-! # Rational restriction and the given product of the pinned lifts -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits

universe u v l g

namespace ClassicalFrame

variable (B : Type u) [Field B] (F : Type v) [Field F] [Algebra B F]
  {K : Type l} [Field K] [Algebra F K] {G : Type g} [Group G] [TopologicalSpace G]
  {k : Kind} {n : ℕ} {U : Frame k n K G} {L : Levi k n} {D : Parabolic G}

/-- The scalar tower for the composite algebra used on splitting fields. -/
theorem compositeTower (K : Type l) [Field K] [Algebra F K] :
    letI := ((algebraMap F K).comp (algebraMap B F)).toAlgebra
    IsScalarTower B F K := by
  let := ((algebraMap F K).comp (algebraMap B F)).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

variable [Algebra B K] [IsScalarTower B F K]

private theorem map_units (t : Bˣ) :
    Units.map (algebraMap B K).toMonoidHom t =
      Units.map (algebraMap F K).toMonoidHom (Units.map (algebraMap B F).toMonoidHom t) :=
  Units.ext (IsScalarTower.algebraMap_apply B F K t.val)

/-- Restrict the realized cocharacters along the embedding of fields. -/
theorem restrict (h : U.Realizes L D F) : U.Realizes L D B := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro y
  have hc := Frame.represents_eval h y
  refine ⟨(Frame.eval h y).comp (Units.map (algebraMap B F).toMonoidHom),
    ?_, fun t => hc.2.1 _, ?_⟩
  · intro t
    rw [map_units B F]
    exact hc.1 _
  · rw [MonoidHom.comp_apply, show Units.map (algebraMap B F).toMonoidHom (-1) = -1 from
      Units.map_neg_one (algebraMap B F)]
    exact hc.2.2

theorem eval_eq (h : U.Realizes L D F) (h' : U.Realizes L D B) (y : L.splitCenter) (t : Bˣ) :
    Frame.eval h' y t = Frame.eval h y (Units.map (algebraMap B F).toMonoidHom t) := by
  apply Subtype.ext
  apply h.1.1
  rw [(Frame.represents_eval h' y).1, (Frame.represents_eval h y).1, map_units B F]

/-- Cancellation in the given product fixes its discrepancy without any
choice of replacement lifts. -/
theorem correction (h : U.Realizes L D F) (h' : U.Realizes L D B)
    {M N : Levi k n} {D' D'' : Parabolic G} (hp : U.Path L M N D D' D'' F)
    {a b : Signed n} (ha : U.Allows a) (hb : U.Allows b) (hra : L.Relative M a)
    (hrb : M.Relative N b) {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''}
    (hr : U.Pinned L M D D' a r.rep) (hs : U.Pinned M N D' D'' b s.rep)
    (ht : U.Pinned L N D D'' (b.comp a) t.rep) (pr : LiftProduct r s t) :
    ∃ q : Correction h' a b r s t, q.p = pr := by
  obtain ⟨g, f, j, x, c, hg, hf, hj, hx, _, hc, _, hsq, hmul, _⟩ := hp a b ha hb hra hrb
  have hg' : g = r.rep := h.1.1 (hg.1.trans hr.1.symm)
  have hf' : f = s.rep := h.1.1 (hf.1.trans hs.1.symm)
  have hj' : j = t.rep := h.1.1 (hj.1.trans ht.1.symm)
  rw [hg', hf', hj'] at hmul
  have hz : pr.z⁻¹ = c (-1) := by
    apply Subtype.ext
    apply mul_left_cancel (a := t.rep)
    rw [← hmul, pr.rep, Subgroup.coe_inv, mul_inv_cancel_right]
  have he : c (-1) = Frame.eval h' x (-1) := by
    rw [eval_eq B F h h', show Units.map (algebraMap B F).toMonoidHom (-1) = -1 from
      Units.map_neg_one (algebraMap B F)]
    exact Subtype.ext (h.1.1 ((hc.1 (-1)).trans ((Frame.represents_eval h x).1 (-1)).symm))
  refine ⟨⟨x, hx, pr, hz.trans he, ?_⟩, rfl⟩
  rwa [← hz, inv_pow, inv_eq_one] at hsq

end ClassicalFrame

theorem classicalFrameRestriction : ClassicalFrameRestrictionStatement.{u,v,l,g} := by
  intro B _ F _ _ K _ _ _ _ G _ _ k n U L D h
  have h' := ClassicalFrame.restrict B F h
  refine ⟨h', ClassicalFrame.eval_eq B F h h', ?_, ?_⟩
  · intro y
    exact (ClassicalFrame.eval_eq B F h h' y (-1)).trans
      (congrArg (Frame.eval h y) (Units.map_neg_one (algebraMap B F)))
  · intro M N D' D'' hp a b ha hb hra hrb r s t hr hs ht pr
    exact ClassicalFrame.correction B F h h' hp ha hb hra hrb hr hs ht pr

end Langlands.Endoscopy.GenericIntertwining
