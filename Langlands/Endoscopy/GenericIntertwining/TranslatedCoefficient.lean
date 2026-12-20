import Langlands.Endoscopy.GenericIntertwining.Translation
import Langlands.Endoscopy.GenericIntertwining.ComponentRestriction
import Langlands.Representation.Whittaker.Transport

/-! # Change of carrier in the Jacquet integral and the translated local coefficient -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory Whittaker

universe g v u

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G} {K U : Subgroup G} {χ : U →* ℂˣ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    {π : ℂ → Representation ℂ D.M V} {τ : ℂ → Representation ℂ D.M W}

/-- A fixed equivalence of the underlying carriers takes flat sections to flat sections. -/
theorem Flat.map (e : ∀ z, (π z).Equiv (τ z)) (he : ∀ z v, e z v = e 0 v)
    {f : ∀ z, D.sections (π z)} (hf : Flat D K π f) :
    Flat D K τ (fun z => D.map (e z) (f z)) := by
  intro z k hk
  rw [Parabolic.map_eval, Parabolic.map_eval, he, hf z k hk]

section

variable [MeasurableSpace G] {c : JacquetCell U} {S A : Set ℂ}

/-- Pull a Jacquet continuation back along a family of equivalences whose
underlying linear map is constant along the parameter line. -/
theorem JacquetCell.Continues.comap (e : ∀ z, (π z).Equiv (τ z)) (he : ∀ z v, e z v = e 0 v)
    {ω : Module.Dual ℂ W} {Ω : ∀ z, functionals U χ (D.ind (τ z))}
    (h : c.Continues χ D K τ ω Ω S A) :
    c.Continues χ D K π (ω.comp (e 0).toLinearEquiv.toLinearMap)
      (fun z => functionalsComap (D.map (e z)) (Ω z)) S A where
  compact := h.compact
  isOpen := h.isOpen
  iwasawa := h.iwasawa
  lifts f := by
    obtain ⟨g,hg,eg⟩ := h.lifts (D.map (e 0) f)
    have hi (z : ℂ) (v : W) : (e z).symm v = (e 0).symm v := by
      apply (e z).toLinearEquiv.injective
      exact ((e z).apply_symm_apply v).trans ((he z _).trans ((e 0).apply_symm_apply v)).symm
    refine ⟨_, hg.map (fun z => (e z).symm) hi, ?_⟩
    rw [eg]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (e 0).symm_apply_apply _
  zero := h.zero
  connected := h.connected
  openSet := h.openSet
  region := h.region
  openRegion := h.openRegion
  nonempty := h.nonempty
  integral z hz f := by
    have eq : c.integrand χ D (π z) (ω.comp (e 0).toLinearEquiv.toLinearMap) f =
        c.integrand χ D (τ z) ω (D.map (e z) f) := by
      funext n
      rw [JacquetCell.integrand, JacquetCell.integrand, Parabolic.map_eval, he]
      rfl
    unfold JacquetCell.HasIntegral
    rw [eq]
    exact h.integral z hz _
  analytic f hf := h.analytic _ (hf.map e he)

/-- For multiplicative lifts the pullback on the final functional has the
same inducing functional and the same Jacquet cell. -/
theorem LiftProduct.continues {a : Lift D F} {b : Lift F E} {w : Lift D E}
    (p : LiftProduct a b w) (hp : p.z = 1) {ω : Module.Dual ℂ V}
    {Λ : ∀ z, functionals U χ (E.ind (w.act (π z)))}
    (h : c.Continues χ E K (fun z => w.act (π z)) ω Λ S A) :
    c.Continues χ E K (fun z => b.act (a.act (π z))) ω
      (fun z => functionalsComap (E.map (p.align (π z))) (Λ z)) S A := by
  have he (z : ℂ) (v : V) : p.align (π z) v = p.align (π 0) v :=
    (p.correction_one (π z) hp v).trans (p.correction_one (π 0) hp v).symm
  have h' := h.comap (fun z => p.align (π z)) he
  have eω : ω.comp (p.align (π 0)).toLinearEquiv.toLinearMap = ω := by
    apply LinearMap.ext
    intro v
    exact congrArg ω (p.correction_one (π 0) hp v)
  rwa [eω] at h'

end

namespace Conjugator

variable (ε : Conjugator D F) (w : Lift D E)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- The residual representative is in the subgroup in the other-component case. -/
theorem residual_mem {H : Subgroup G} (r : Component.Reflection H ε.rep) (hw : w.rep ∉ H) :
    (ε.residual w).rep ∈ H := by
  have h := H.inv_mem (r.coset w.rep⁻¹ (fun hx => hw (H.inv_mem_iff.mp hx)))
  rw [mul_inv_rev, inv_inv] at h
  exact h

/-- The Jacquet functional on the residual target, obtained from the given
functional for the single Weyl lift. -/
def residualTarget (ρ : Representation ℂ D.M V) (Λ : functionals U χ (E.ind (w.act ρ))) :
    functionals U χ (E.ind ((ε.residual w).act (ε.toLift.act ρ))) :=
  functionalsComap (E.map ((ε.factor w).align ρ)) Λ

theorem residual_continues [MeasurableSpace G] {c : JacquetCell U} {S A : Set ℂ}
    {ω : Module.Dual ℂ V} {Λ : ∀ z, functionals U χ (E.ind (w.act (π z)))}
    (h : c.Continues χ E K (fun z => w.act (π z)) ω Λ S A) :
    c.Continues χ E K (fun z => (ε.residual w).act (ε.toLift.act (π z))) ω
      (fun z => ε.residualTarget w (π z) (Λ z)) S A :=
  (ε.factor w).continues rfl h

/-- The local coefficient identity on the translated source gives the
identity with `L(ε)` on the original source, for matching quotient measures. -/
theorem coefficient (ρ : Representation ℂ D.M V) (hM : IsClosed (D.M : Set G)) (hρ : IsSmooth ρ)
    [MeasurableSpace (ε.residual w).domain] [BorelSpace (ε.residual w).domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {μ : Measure (ε.residual w).domain} {ν : Measure w.domain}
    (hp : MeasurePreserving (ε.quotient w) μ ν)
    {J : (F.ind (ε.toLift.act ρ)).IntertwiningMap (E.ind ((ε.residual w).act (ε.toLift.act ρ)))}
    {T : (D.ind ρ).IntertwiningMap (E.ind (w.act ρ))}
    (hJ : (ε.residual w).Realizes (ε.toLift.act ρ) μ J) (hT : w.Realizes ρ ν T)
    {Ω : functionals U χ (F.ind (ε.toLift.act ρ))} {Λ : functionals U χ (E.ind (w.act ρ))}
    {C : ℂ} (hc : ∀ g, C * (ε.residualTarget w ρ Λ).val (J g) = Ω.val g)
    (f : D.sections ρ) : C * Λ.val (T f) = Ω.val (ε.left ρ f) := by
  rw [ε.eq_translate w ρ hM hρ hp hJ hT]
  exact hc (ε.left ρ f)

/-- Use the residual identity with any given Jacquet continuation on the
residual target. Agreement on the integration region identifies its value at zero. -/
theorem coefficient_of_continuation [MeasurableSpace G] {c : JacquetCell U} {S A : Set ℂ}
    {ω : Module.Dual ℂ V} {Λ : ∀ z, functionals U χ (E.ind (w.act (π z)))}
    {Λ' : ∀ z, functionals U χ (E.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (h : c.Continues χ E K (fun z => w.act (π z)) ω Λ S A)
    (h' : c.Continues χ E K (fun z => (ε.residual w).act (ε.toLift.act (π z))) ω Λ' S A)
    (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth (π 0))
    [MeasurableSpace (ε.residual w).domain] [BorelSpace (ε.residual w).domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {μ : Measure (ε.residual w).domain} {ν : Measure w.domain}
    (hp : MeasurePreserving (ε.quotient w) μ ν)
    {J : (F.ind (ε.toLift.act (π 0))).IntertwiningMap
      (E.ind ((ε.residual w).act (ε.toLift.act (π 0))))}
    {T : (D.ind (π 0)).IntertwiningMap (E.ind (w.act (π 0)))}
    (hJ : (ε.residual w).Realizes (ε.toLift.act (π 0)) μ J) (hT : w.Realizes (π 0) ν T)
    {Ω : functionals U χ (F.ind (ε.toLift.act (π 0)))}
    {C : ℂ} (hc : ∀ g, C * (Λ' 0).val (J g) = Ω.val g)
    (f : D.sections (π 0)) : C * (Λ 0).val (T f) = Ω.val (ε.left (π 0) f) := by
  apply ε.coefficient w (π 0) hM hπ hp hJ hT _ f
  rw [← h'.unique_zero (ε.residual_continues w h)]
  exact hc

end Conjugator
end Langlands.Endoscopy.GenericIntertwining
