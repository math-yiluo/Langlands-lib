import Langlands.Endoscopy.Classical.TitsEvenSpecialGeneric

/-! # Generic summands for operators given on `SO_{2m+2}` inside `O_{2m+2}`

`specialFixesGeneric` starts from a Weyl lift, operators and extensions on the matrix model.
This module starts from such data on `special m d`, for the parabolic
`specialParabolic fullParabolicStatement s`. It moves them to the matrix model along the inverse
of `specialEquiv F m d`, and deduces that the self-maps on `special m d` fix the generic summands
when the moved self-maps do.

The general part, for a transport `t` along `e.symm` with `e : G ≃ₜ* H`, is
`Lift.fixesGeneric_of_transport_symm`; `specialFixesGeneric_of_special` is its instance for
`specialTransport_symm s`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- A transport along `e` gives a transport along `e.symm` in the other direction. -/
theorem Parabolic.Transport.symm {e : H ≃ₜ* G} {D' : Parabolic H} {D : Parabolic G}
    (t : D'.Transport e D) : D.Transport e.symm D' :=
  ⟨fun x => by rw [t.parabolic, e.apply_symm_apply],
    fun x => by rw [t.levi, e.apply_symm_apply],
    fun x => by rw [t.radical, e.apply_symm_apply]⟩

/-- Restricting along `e.symm` and then along `e` gives back the representation. -/
def cancelEquiv (e : H ≃ₜ* G) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) :
    Representation.Equiv ((ρ.comp e.symm.toMonoidHom).comp e.toMonoidHom) ρ :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V) (fun h => by
    change LinearMap.id ∘ₗ ρ (e.symm (e h)) = ρ h ∘ₗ LinearMap.id
    rw [e.symm_apply_apply]
    rfl)

@[simp] theorem cancelEquiv_apply (e : H ≃ₜ* G) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (x : V) : cancelEquiv e ρ x = x := rfl

/-- The inverse of `pullbackEquiv f A` acts as the inverse of `A`. -/
@[simp] theorem pullbackEquiv_symm_apply {K L V V' : Type*} [Monoid K] [Monoid L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (f : K →* L)
    {π : Representation ℂ L V} {σ : Representation ℂ L V'} (A : π.Equiv σ) (x : V') :
    (pullbackEquiv f A).symm x = A.symm x := rfl

/-- The inverse of the identification `t.ind π` carries the transported self-map on `H` to the
self-map `w.selfMap π R A` on `G`. -/
theorem Lift.selfMap_transport_symm [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] {e : H ≃ₜ* G} {D' : Parabolic H}
    {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V] (w : Lift D D)
    (t : D'.Transport e D) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π))) (A : (w.act π).Equiv π)
    (z : D'.sections (π.comp t.leviEquiv.toMonoidHom)) :
    w.selfMap π R A ((t.ind π).symm z) =
      (t.ind π).symm ((w.transport t t).selfMap (π.comp t.leviEquiv.toMonoidHom)
        (w.transportOperator t t π R) (w.transportExtension t π A) z) := by
  have hz := w.selfMap_transport t π R A ((t.ind π).symm z)
  rw [Representation.Equiv.apply_symm_apply] at hz
  rw [← hz, Representation.Equiv.symm_apply_apply]

/-- Let `t` carry `D'` onto `D` along `e.symm`, where `e : G ≃ₜ* H`. Restricting along `e` the
normalized induction from `D'` of `π` moved to the Levi of `D'` gives the normalized induction
from `D` of `π`. -/
def Parabolic.Transport.pullback [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {e : G ≃ₜ* H} {D' : Parabolic H}
    {D : Parabolic G} (t : D'.Transport e.symm D) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V) :
    Representation.Equiv ((D'.ind (π.comp t.leviEquiv.toMonoidHom)).comp e.toMonoidHom)
      (D.ind π) :=
  (pullbackEquiv e.toMonoidHom (t.ind π)).symm.trans (cancelEquiv e _)

@[simp] theorem Parabolic.Transport.pullback_apply [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [LocallyCompactSpace H] [NonarchimedeanGroup H] {e : G ≃ₜ* H}
    {D' : Parabolic H} {D : Parabolic G} (t : D'.Transport e.symm D) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V) (f : D'.sections (π.comp t.leviEquiv.toMonoidHom)) :
    t.pullback π f = (t.ind π).symm f := rfl

/-- Let `t` carry `D'` onto `D` along `e.symm`, where `e : G ≃ₜ* H`, and let `w`, `T a` and
`B a` be a Weyl lift, intertwining operators and extensions for `D`. If the self-maps of the
data moved to `H` along `t` fix every `(U, χ)`-generic summand of the splittings `Δ a`
transferred along `t.pullback`, then the self-maps `w.selfMap (σ a) (T a) (B a)` fix every
generic summand of `Δ a` for `U.comap e` and the pulled back character. -/
theorem Lift.fixesGeneric_of_transport_symm [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] {e : G ≃ₜ* H} {D' : Parabolic H}
    {D : Parabolic G} (t : D'.Transport e.symm D) (w : Lift D D)
    {J : Type*} {X : J → Type v} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (σ : ∀ a, Representation ℂ D.M (X a))
    (T : ∀ a, (D.ind (σ a)).IntertwiningMap (D.ind (w.act (σ a))))
    (B : ∀ a, (w.act (σ a)).Equiv (σ a)) (U : Subgroup H) (χ : U →* ℂˣ)
    (Δ : ∀ a, Tempered.Splitting (D.ind (σ a)))
    (h : Tempered.FixesGeneric
      (fun a => (w.transport t t).selfMap ((σ a).comp t.leviEquiv.toMonoidHom)
        (w.transportOperator t t (σ a) (T a)) (w.transportExtension t (σ a) (B a)))
      (fun a => (Δ a).transfer e (t.pullback (σ a))) U χ) :
    Tempered.FixesGeneric (fun a => w.selfMap (σ a) (T a) (B a)) Δ
      (U.comap e.toMonoidHom) (Tempered.comapCharacter e.toMonoidHom U χ) :=
  Tempered.fixesGeneric_of_transfer e (fun a => t.pullback (σ a))
    (fun a => (w.transport t t).selfMap ((σ a).comp t.leviEquiv.toMonoidHom)
      (w.transportOperator t t (σ a) (T a)) (w.transportExtension t (σ a) (B a)))
    (fun a => w.selfMap (σ a) (T a) (B a))
    (fun a z => w.selfMap_transport_symm t (σ a) (T a) (B a) z) Δ U χ h

end Langlands.Endoscopy.GenericIntertwining

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints PadicFull

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

/-- The inverse of `specialEquiv F m d` carries the standard parabolic of the matrix model
attached to `stableFlag s` onto `specialParabolic fullParabolicStatement s`. -/
theorem specialTransport_symm (s : StandardFlag m d) :
    Parabolic.Transport (specialEquiv F m d).symm (standardParabolic F (stableFlag s))
      (specialParabolic fullParabolicStatement s) :=
  (specialTransport_full s).symm

/-- Let `u`, `T a` and `B a` be a Weyl lift, intertwining operators and extensions for
`specialParabolic fullParabolicStatement s`, and let `Δ a` be splittings of the induced
representations of `special m d`. Move the lift, operators and extensions to the matrix model
along `specialTransport_symm s`. If the moved self-maps fix every `(U, χ)`-generic summand of
the splittings transferred along `(specialTransport_symm s).pullback`, then the self-maps
`u.selfMap (σ a) (T a) (B a)` fix every generic summand of `Δ a` for
`U.comap (specialEquiv F m d)` and the pulled back character. -/
theorem specialFixesGeneric_of_special (s : StandardFlag m d)
    (u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s))
    {J : Type*} {X : J → Type*} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (σ : ∀ a, Representation ℂ (specialParabolic fullParabolicStatement s).M (X a))
    (T : ∀ a, ((specialParabolic fullParabolicStatement s).ind (σ a)).IntertwiningMap
      ((specialParabolic fullParabolicStatement s).ind (u.act (σ a))))
    (B : ∀ a, (u.act (σ a)).Equiv (σ a))
    (U : Subgroup (points m d)) (χ : U →* ℂˣ)
    (Δ : ∀ a, Tempered.Splitting ((specialParabolic fullParabolicStatement s).ind (σ a)))
    (h : Tempered.FixesGeneric
      (fun a => (u.transport (specialTransport_symm s) (specialTransport_symm s)).selfMap
        ((σ a).comp (specialTransport_symm s).leviEquiv.toMonoidHom)
        (u.transportOperator (specialTransport_symm s) (specialTransport_symm s) (σ a) (T a))
        (u.transportExtension (specialTransport_symm s) (σ a) (B a)))
      (fun a => (Δ a).transfer (specialEquiv F m d) ((specialTransport_symm s).pullback (σ a)))
      U χ) :
    Tempered.FixesGeneric (fun a => u.selfMap (σ a) (T a) (B a)) Δ
      (U.comap (specialEquiv F m d).toMonoidHom)
      (Tempered.comapCharacter (specialEquiv F m d).toMonoidHom U χ) :=
  Lift.fixesGeneric_of_transport_symm (specialTransport_symm s) u σ T B U χ Δ h

end Langlands.Endoscopy.ClassicalTits.Even
