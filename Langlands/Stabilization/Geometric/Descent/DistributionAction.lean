import Langlands.Stabilization.Geometric.Descent.LocalLifts

/-! # Descent of the conjugation action on a family of distributions -/

noncomputable section

open Langlands.Global

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)} {j : G.Indices S}
    {x : Q.ComponentPoints S (q.indicesAt S j)}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ι : Type w}
    (R : V →ₗ[ℂ] ((localLiftProjection q x).ker → ℂ)) (E : ι ↪ (V →ₗ[ℂ] ℂ))

/-- Pull a test back along conjugation on the local descendant. Only the
restriction of the test to the descendant enters the equality. -/
def ConjugateTest (g : localLifts q x) (f t : V) : Prop :=
  ∀ y, R t y = R f (localLiftConjugation q x g y)

/-- Closure of the tests, invariance of the distributions under the descendant
and preservation of the chosen set of linear forms by lifted conjugation. -/
structure ConjugationCompatible : Prop where
  tests : ∀ g f, ∃ t, ConjugateTest R g f t
  inner : ∀ g ∈ (localLiftProjection q x).ker, ∀ i f t,
    ConjugateTest R g f t → E i f = E i t
  preserved : ∀ g i, ∃ b, ∀ f t, ConjugateTest R g f t → E b f = E i t

namespace ConjugationCompatible

variable {R E} (h : ConjugationCompatible R E)

/-- The label of the conjugated distribution. -/
def translate (g : localLifts q x) (i : ι) : ι := (h.preserved g i).choose

theorem translate_apply (g : localLifts q x) (i : ι) {f t : V} (ht : ConjugateTest R g f t) :
    E (h.translate g i) f = E i t := (h.preserved g i).choose_spec f t ht

theorem translate_eq_iff (g : localLifts q x) (i b : ι) : h.translate g i = b ↔
    ∀ f t, ConjugateTest R g f t → E b f = E i t := by
  constructor
  · rintro rfl f t ht
    exact h.translate_apply g i ht
  · intro hb
    apply E.injective
    ext f
    obtain ⟨t, ht⟩ := h.tests g f
    exact (h.translate_apply g i ht).trans (hb f t ht).symm

theorem translate_of_mem_ker {g : localLifts q x} (hg : g ∈ (localLiftProjection q x).ker)
    (i : ι) : h.translate g i = i :=
  (h.translate_eq_iff g i i).mpr (h.inner g hg i)

theorem translate_one (i : ι) : h.translate 1 i = i :=
  h.translate_of_mem_ker (Subgroup.one_mem _) i

theorem translate_mul (g k : localLifts q x) (i : ι) :
    h.translate (g * k) i = h.translate g (h.translate k i) := by
  apply (h.translate_eq_iff _ _ _).mpr
  intro f t ht
  obtain ⟨s, hs⟩ := h.tests g f
  rw [h.translate_apply _ _ hs]
  apply h.translate_apply
  intro y
  rw [ht y, hs, map_mul]
  rfl

/-- Conjugation by the lifts permutes the labels. -/
def liftAction : localLifts q x →* Equiv.Perm ι where
  toFun g :=
    { toFun := h.translate g
      invFun := h.translate g⁻¹
      left_inv := fun i => by rw [← h.translate_mul, inv_mul_cancel, h.translate_one]
      right_inv := fun i => by rw [← h.translate_mul, mul_inv_cancel, h.translate_one] }
  map_one' := Equiv.ext h.translate_one
  map_mul' g k := Equiv.ext (h.translate_mul g k)

theorem ker_le : (localLiftProjection q x).ker ≤ h.liftAction.ker := by
  intro g hg
  exact MonoidHom.mem_ker.mpr (Equiv.ext (h.translate_of_mem_ker hg))

/-- Conjugation on the labels by the rational component group. -/
def action : LocalRationalComponents x →* Equiv.Perm ι :=
  (QuotientGroup.lift _ h.liftAction h.ker_le).comp (localLiftQuotient q x).symm.toMonoidHom

theorem action_projection (g : localLifts q x) (i : ι) :
    h.action (localLiftProjection q x g) i = h.translate g i := by
  have he : (localLiftQuotient q x).symm (localLiftProjection q x g) =
      QuotientGroup.mk (s := (localLiftProjection q x).ker) g :=
    (localLiftQuotient q x).symm_apply_apply (QuotientGroup.mk g)
  change QuotientGroup.lift _ h.liftAction h.ker_le
    ((localLiftQuotient q x).symm (localLiftProjection q x g)) i = _
  rw [he]
  rfl

/-- The distinct unipotent indices reached by conjugation. -/
def orbit (i : ι) : Set ι := Set.range fun c => h.action c i

theorem orbit_finite (i : ι) : (h.orbit i).Finite := Set.finite_range _

theorem mem_orbit_iff (i b : ι) : b ∈ h.orbit i ↔
    ∃ g : localLifts q x, ∀ f t, ConjugateTest R g f t → E b f = E i t := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := localLiftProjection_surjective q x c
    exact ⟨g, (h.translate_eq_iff _ _ _).mp ((h.action_projection g i).symm.trans hc)⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, (h.action_projection g i).trans ((h.translate_eq_iff g i b).mpr hg)⟩

end ConjugationCompatible
end Langlands.Stabilization.Geometric.Descent
