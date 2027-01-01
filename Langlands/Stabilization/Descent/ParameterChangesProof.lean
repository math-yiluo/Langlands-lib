import Langlands.Stabilization.Descent.ParameterChanges
import Langlands.Stabilization.Descent.ChamberParametersProof
import Langlands.Stabilization.TwistedElliptic.MWParametersProof

/-! # Positive representatives under localization and endoscopic change -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D}

private theorem pair_omega (C : Comparison M) (p : MW.Raw A D) (σ : Gal F) :
    (C.pair p).omega σ = value p σ :=
  Subtype.ext (C.omega p σ)

/-- The pullback of the changed pair has the prescribed left cosets at every lift. -/
private theorem endoscopic_iff {L' : QuasiSplitChart F}
    {G' : GroupScheme (Spec (CommRingCat.of F))} {θ' : G' ≅ G'}
    {A' : MW.Frame L'} {D' : TwistedInnerForm θ' L'} {M' : Model A' D'}
    (C : Comparison M) (C' : Comparison M') (f : Change M.coords M'.coords)
    (hf : f.IsEndoscopic) (p : MW.Raw A D) (x : MW.Raw A' D')
    (hx : C'.pair x = f.onPair (C.pair p)) (q : MW.Parameter A' D') :
    EndoscopicImage f p q ↔ x.SameCosets q.val := by
  have hm : x.mu = f.torus p.mu := by
    rw [← C'.mu x, hx]
    exact congrArg f.torus (C.mu p)
  have hw (σ : Gal F) : x.ω σ =
      (show A'.T.weyl from f.weyl (value p σ) * f.shift σ).val := by
    rw [← C'.omega x σ, hx]
    simp only [Change.onPair, hf.1, MonoidHom.id_apply, pair_omega]
  unfold EndoscopicImage MW.Raw.SameCosets
  simp only [hm, hw]
  constructor
  · rintro ⟨e, h⟩
    exact ⟨e.symm, e ▸ h⟩
  · rintro ⟨e, h⟩
    exact ⟨e.symm, e ▸ h⟩

private theorem square_on_classes {k l : Type} [Field k] [Field l]
    {P B : Coordinates k} {U V : Coordinates l}
    (f : Change P B) (g : Change U V) (r : Change P U) (s : Change B V)
    (hf : f.IsEndoscopic) (hg : g.IsEndoscopic) (hr : r.IsRestriction) (hs : s.IsRestriction)
    (hΓ : r.restrict = s.restrict) (hm : ∀ m, s.torus (f.torus m) = g.torus (r.torus m))
    (hw : ∀ w, s.weyl (f.weyl w) = g.weyl (r.weyl w))
    (hc : ∀ σ, s.weyl (f.shift (s.restrict σ)) = g.shift σ) (z : Stab P) :
    s.onStab (f.onStab z) = g.onStab (r.onStab z) := by
  induction z using Quot.inductionOn with
  | _ p =>
    change (s.onPair (f.onPair p)).classOf = (g.onPair (r.onPair p)).classOf
    apply (Pair.classOf_eq_iff _ _).mpr
    refine ⟨1, by simp [Change.onPair, hm], fun σ => ⟨1, Subgroup.one_mem _, ?_⟩⟩
    simp only [Change.onPair, hf.1, hg.1, MonoidHom.id_apply, hr.2, hs.2, hΓ,
      map_mul, hw, hc, inv_one, map_one, mul_one, one_mul]

/-- Mœglin–Waldspurger VII.1.4 and VII.1.7 in the two systems of coordinates. -/
theorem parameterChanges : ParameterChangesStatement := by
  intro F _ _ L G θ A D M C
  constructor
  · intro v B r hr p
    have hm : (r.onPair (C.pair p.val)).mu = r.torus p.val.mu := congrArg r.torus (C.mu p.val)
    have hw : ∀ σ, (r.onPair (C.pair p.val)).omega σ = r.weyl (value p.val (r.restrict σ)) := by
      intro σ
      simp only [Change.onPair, hr.2, mul_one, pair_omega]
    refine ⟨hm, hw, fun H => ?_⟩
    rw [C.phi_mk]
    simp only [← hm, ← hw]
    let x := r.onPair (C.pair p.val)
    refine ⟨H.normalize x, ⟨H.normalize_normalized x, rfl, fun σ => H.correct_mem _ _,
      H.normalize_classOf x⟩, ?_⟩
    rintro q ⟨hq, hμ, hω, _⟩
    apply hq.eq_normalize hμ
    rw [← hμ]
    exact hω
  · intro L' G' θ' A' D' M' C' f hf p
    let x := C'.pair.symm (f.onPair (C.pair p.val))
    have hx : C'.pair x = f.onPair (C.pair p.val) := C'.pair.apply_symm_apply _
    have h := endoscopic_iff C C' f hf p.val x hx
    constructor
    · obtain ⟨q, hq, hu⟩ := (((mwParameters L').2 A').2 D').1 x
      exact ⟨q, (h q).mpr hq, fun y hy => hu y ((h y).mp hy)⟩
    · intro q hq
      rw [← C'.phi_inv x q ((h q).mp hq), C'.phi.apply_symm_apply, hx, C.phi_mk]
      rfl
  · intro v B U V f g r s hf hg hr hs hΓ hm hw hc z
    exact square_on_classes f g r s hf hg hr hs hΓ hm hw hc (C.phi z)

end Langlands.Stabilization.Descent.PrenormParameters
