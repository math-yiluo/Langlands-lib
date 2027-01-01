import Langlands.Stabilization.Descent.NonstandardOrbital
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Descent of normalized Lie transfer and the dual criterion -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global Endoscopy.Nonstandard Endoscopy.SimultaneousTransfer

private theorem same_image {U V W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (a : U →ₗ[ℂ] W) (b : V →ₗ[ℂ] W) (ha : Function.Injective a) (hb : Function.Injective b)
    (h : LinearMap.range a = LinearMap.range b) :
    ∃ e : U ≃ₗ[ℂ] V, ∀ x, b (e x) = a x := by
  let u := LinearEquiv.ofInjective a ha
  let v := LinearEquiv.ofInjective b hb
  let i := LinearEquiv.ofEq _ _ h
  refine ⟨u.trans (i.trans v.symm), fun x => ?_⟩
  exact congrArg Subtype.val (v.apply_symm_apply (i (u x)))

private theorem evals_injective (A : Tests.{0,0}) : Function.Injective (LinearMap.pi A.eval) :=
  fun x y h => (orbitalQuotient A).2 x y (congrFun h)

variable {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
  {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B}

namespace Data

variable (D : Data T dg dh)

theorem matches_iff (f : tests A) (g : tests B) :
    Matches T dg dh f g ↔
      LinearMap.pi D.left.eval (D.left.classOf f) = LinearMap.pi D.right.eval (D.right.classOf g) := by
  refine Iff.trans (b := ∀ r : Row T dg dh,
    r.left.form (D.first r) f = r.right.form (D.second r) g) ?_
    ⟨fun h => funext h, fun h r => congrFun h r⟩
  unfold Matches
  simp only [Family.form, LinearMap.sum_apply, Orbit.form, LinearMap.coe_mk, AddHom.coe_mk,
    Family.sum]

theorem exists_unique (h : BothWays T dg dh) : ∃! e, D.Identifies e := by
  have he : LinearMap.range (LinearMap.pi D.left.eval) =
      LinearMap.range (LinearMap.pi D.right.eval) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨f, rfl⟩ := D.left.kernel.mkQ_surjective x
      obtain ⟨g, hg⟩ := h.1 f
      exact ⟨D.right.classOf g, ((D.matches_iff f g).mp hg).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨g, rfl⟩ := D.right.kernel.mkQ_surjective y
      obtain ⟨f, hf⟩ := h.2 g
      exact ⟨D.left.classOf f, (D.matches_iff f g).mp hf⟩
  obtain ⟨e, heval⟩ := same_image (W := Row T dg dh → ℂ) (LinearMap.pi D.left.eval)
    (LinearMap.pi D.right.eval) (evals_injective D.left) (evals_injective D.right) he
  have heq : D.Identifies e := by
    intro f g
    rw [← (evals_injective D.right).eq_iff]
    erw [heval]
    exact (D.matches_iff f g).symm
  refine ⟨e, heq, ?_⟩
  intro e' he'
  apply LinearEquiv.ext
  intro x
  obtain ⟨f, rfl⟩ := D.left.kernel.mkQ_surjective x
  obtain ⟨g, hg⟩ := h.1 f
  exact ((he' f g).mpr hg).trans ((heq f g).mpr hg).symm

variable {D} {e : D.left.Q ≃ₗ[ℂ] D.right.Q}

theorem Identifies.bothWays (he : D.Identifies e) : BothWays T dg dh := by
  constructor
  · intro f
    obtain ⟨g, hg⟩ := D.right.kernel.mkQ_surjective (e (D.left.classOf f))
    exact ⟨g, (he f g).mp hg.symm⟩
  · intro g
    obtain ⟨f, hf⟩ := D.left.kernel.mkQ_surjective (e.symm (D.right.classOf g))
    exact ⟨f, (he f g).mp (e.eq_symm_apply.mp hf)⟩

theorem Identifies.dual_iff (he : D.Identifies e) (d : Module.Dual ℂ D.left.Q)
    (d' : Module.Dual ℂ D.right.Q) : d'.comp e.toLinearMap = d ↔
      ∀ (f : tests A) (g : tests B), Matches T dg dh f g →
        d (D.left.classOf f) = d' (D.right.classOf g) := by
  constructor
  · rintro rfl f g h
    exact congrArg d' ((he f g).mpr h)
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := D.left.kernel.mkQ_surjective x
    obtain ⟨g, hg⟩ := he.bothWays.1 f
    exact (congrArg d' ((he f g).mpr hg)).trans (h f g hg).symm

end Data

theorem nonstandardOrbital : NonstandardOrbitalStatement := by
  intro F _ _ v A B T dg dh D
  exact ⟨⟨D.exists_unique, fun ⟨_, he, _⟩ => he.bothWays⟩, fun _ he => he.dual_iff⟩

end Langlands.Stabilization.Descent.Nonstandard.Local
