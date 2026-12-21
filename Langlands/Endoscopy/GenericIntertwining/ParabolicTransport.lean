import Langlands.Endoscopy.GenericIntertwining.Models

/-! # Normalized parabolic induction across an isomorphism of groups

An isomorphism of topological groups `e : H ≃ₜ* G` that carries the parabolic, Levi and
radical of a decomposition `D'` of `H` onto those of a decomposition `D` of `G` identifies
the restriction along `e` of normalized induction from `D` with normalized induction from
`D'`. The identification is precomposition of sections with `e`. It carries Weyl lifts,
intertwining operators and extended self-maps on `G` to the corresponding objects on `H`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport

universe u v v'

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {V' : Type v'} [AddCommGroup V'] [Module ℂ V']

/-- The ambient isomorphism `e` carries the parabolic, Levi and radical of `D'` onto those
of `D`. -/
structure Parabolic.Transport (e : H ≃ₜ* G) (D' : Parabolic H) (D : Parabolic G) : Prop where
  parabolic : ∀ x : H, x ∈ D'.P ↔ e x ∈ D.P
  levi : ∀ x : H, x ∈ D'.M ↔ e x ∈ D.M
  radical : ∀ x : H, x ∈ D'.N ↔ e x ∈ D.N

/-- Restriction of a representation of `G` along `e`, applied to an intertwining map. -/
def pullbackMap (e : H ≃ₜ* G) {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] {ρ : Representation ℂ G X} {σ : Representation ℂ G Y}
    (R : ρ.IntertwiningMap σ) :
    Representation.IntertwiningMap (ρ.comp e.toMonoidHom) (σ.comp e.toMonoidHom) where
  toLinearMap := R.toLinearMap
  isIntertwining' h := R.isIntertwining' (e h)

@[simp] theorem pullbackMap_apply (e : H ≃ₜ* G) {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ G X} {σ : Representation ℂ G Y}
    (R : ρ.IntertwiningMap σ) (x : X) : pullbackMap e R x = R x := rfl

/-- Restriction along a group homomorphism, applied to an equivalence of representations. -/
def pullbackEquiv {K L : Type*} [Monoid K] [Monoid L] (f : K →* L)
    {π : Representation ℂ L V} {σ : Representation ℂ L V'} (A : π.Equiv σ) :
    Representation.Equiv (π.comp f) (σ.comp f) :=
  Representation.Equiv.mk A.toLinearEquiv (fun k => A.isIntertwining' (f k))

@[simp] theorem pullbackEquiv_apply {K L : Type*} [Monoid K] [Monoid L] (f : K →* L)
    {π : Representation ℂ L V} {σ : Representation ℂ L V'} (A : π.Equiv σ) (x : V) :
    pullbackEquiv f A x = A x := rfl

namespace Parabolic.Transport

variable {e : H ≃ₜ* G} {D' : Parabolic H} {D : Parabolic G}

/-- The induced isomorphism of Levi subgroups. -/
def leviEquiv (t : D'.Transport e D) : D'.M ≃ₜ* D.M := subgroupEquiv e t.levi

/-- The induced isomorphism of parabolic subgroups. -/
def parabolicEquiv (t : D'.Transport e D) : D'.P ≃ₜ* D.P := subgroupEquiv e t.parabolic

@[simp] theorem leviEquiv_apply (t : D'.Transport e D) (x : D'.M) :
    (t.leviEquiv x : G) = e x := rfl

@[simp] theorem leviEquiv_symm_apply (t : D'.Transport e D) (x : D.M) :
    (t.leviEquiv.symm x : H) = e.symm x := rfl

@[simp] theorem parabolicEquiv_apply (t : D'.Transport e D) (p : D'.P) :
    (t.parabolicEquiv p : G) = e p := rfl

/-- The Levi projections correspond. -/
theorem projection (t : D'.Transport e D) (p : D'.P) :
    t.leviEquiv (D'.split.projection p) = D.split.projection (t.parabolicEquiv p) :=
  projection_transport D.split D'.split e t.parabolic t.levi t.radical p

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace H] [NonarchimedeanGroup H]

/-- The positive half moduli correspond. -/
theorem half (t : D'.Transport e D) (p : D'.P) :
    D'.half.toMonoidHom p = D.half.toMonoidHom (t.parabolicEquiv p) :=
  closedHalfCharacter_transport e t.radical t.parabolic D.closed D'.closed
    D.split.le_normalizer D'.split.le_normalizer p

/-- Precomposition with `e` identifies the restriction to `H` of normalized induction from `D`
with normalized induction from `D'` of the transported inducing representation. -/
def ind (t : D'.Transport e D) (π : Representation ℂ D.M V) :
    Representation.Equiv ((D.ind π).comp e.toMonoidHom)
      (D'.ind (π.comp t.leviEquiv.toMonoidHom)) :=
  Induction.precomposeSmoothInducedGroupEquiv e t.parabolicEquiv.toMulEquiv (fun _ => rfl)
    (fun p => by
      change ((D.half.toMonoidHom (t.parabolicEquiv p) : ℂ) •
          π (D.split.projection (t.parabolicEquiv p))) =
        (D'.half.toMonoidHom p : ℂ) • π (t.leviEquiv (D'.split.projection p))
      rw [t.half p, t.projection p])

@[simp] theorem ind_eval (t : D'.Transport e D) (π : Representation ℂ D.M V)
    (f : D.sections π) (x : H) :
    D'.eval (π.comp t.leviEquiv.toMonoidHom) (t.ind π f) x = D.eval π f (e x) := rfl

@[simp] theorem ind_symm_eval (t : D'.Transport e D) (π : Representation ℂ D.M V)
    (f : D'.sections (π.comp t.leviEquiv.toMonoidHom)) (x : G) :
    D.eval π ((t.ind π).symm f) x = D'.eval (π.comp t.leviEquiv.toMonoidHom) f (e.symm x) :=
  rfl

/-- Transport of an intertwining map between normalized inductions on `G`. -/
def operator {E' : Parabolic H} {E : Parabolic G} (t : D'.Transport e D)
    (s : E'.Transport e E) {π : Representation ℂ D.M V} {σ : Representation ℂ E.M V'}
    (R : (D.ind π).IntertwiningMap (E.ind σ)) :
    (D'.ind (π.comp t.leviEquiv.toMonoidHom)).IntertwiningMap
      (E'.ind (σ.comp s.leviEquiv.toMonoidHom)) :=
  (s.ind σ).toIntertwiningMap.comp
    ((pullbackMap e R).comp (t.ind π).symm.toIntertwiningMap)

@[simp] theorem operator_eval {E' : Parabolic H} {E : Parabolic G} (t : D'.Transport e D)
    (s : E'.Transport e E) {π : Representation ℂ D.M V} {σ : Representation ℂ E.M V'}
    (R : (D.ind π).IntertwiningMap (E.ind σ))
    (f : D'.sections (π.comp t.leviEquiv.toMonoidHom)) (x : H) :
    E'.eval (σ.comp s.leviEquiv.toMonoidHom) (t.operator s R f) x =
      E.eval σ (R ((t.ind π).symm f)) (e x) := rfl

/-- The operator transport intertwines the two identifications. -/
theorem operator_ind {E' : Parabolic H} {E : Parabolic G} (t : D'.Transport e D)
    (s : E'.Transport e E) {π : Representation ℂ D.M V} {σ : Representation ℂ E.M V'}
    (R : (D.ind π).IntertwiningMap (E.ind σ)) (f : D.sections π) :
    t.operator s R (t.ind π f) = s.ind σ (R f) := by
  change s.ind σ (R ((t.ind π).symm (t.ind π f))) = s.ind σ (R f)
  rw [Representation.Equiv.symm_apply_apply]

end Parabolic.Transport

namespace Lift

variable {e : H ≃ₜ* G} {D' E' : Parabolic H} {D E : Parabolic G}

/-- The lift on `H` whose representative corresponds to that of `w` under `e`. -/
def transport (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E) : Lift D' E' where
  rep := e.symm w.rep
  carries x := by
    rw [t.levi x, s.levi, w.carries]
    simp only [map_mul, map_inv, e.apply_symm_apply]

@[simp] theorem transport_rep (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E) :
    (w.transport t s).rep = e.symm w.rep := rfl

variable [NonarchimedeanGroup G] [NonarchimedeanGroup H]

/-- The Levi isomorphisms of the two lifts correspond. -/
theorem transport_levi (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E)
    (x : D'.M) : s.leviEquiv ((w.transport t s).levi x) = w.levi (t.leviEquiv x) := by
  apply Subtype.ext
  change e (e.symm w.rep * (x : H) * (e.symm w.rep)⁻¹) = w.rep * e x * w.rep⁻¹
  simp only [map_mul, map_inv, e.apply_symm_apply]

theorem transport_levi_symm (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E)
    (x : E'.M) : t.leviEquiv ((w.transport t s).levi.symm x) = w.levi.symm (s.leviEquiv x) := by
  apply w.levi.injective
  rw [← transport_levi, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- The transported Weyl translate is the Weyl translate of the transported representation;
the underlying linear map is the identity. -/
def actEquiv (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E)
    (π : Representation ℂ D.M V) :
    Representation.Equiv ((w.transport t s).act (π.comp t.leviEquiv.toMonoidHom))
      ((w.act π).comp s.leviEquiv.toMonoidHom) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V) (fun x => by
    change LinearMap.id ∘ₗ π (t.leviEquiv ((w.transport t s).levi.symm x)) =
      π (w.levi.symm (s.leviEquiv x)) ∘ₗ LinearMap.id
    rw [transport_levi_symm, LinearMap.id_comp, LinearMap.comp_id])

@[simp] theorem actEquiv_apply (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E)
    (π : Representation ℂ D.M V) (x : V) : w.actEquiv t s π x = x := rfl

@[simp] theorem actEquiv_symm_apply (w : Lift D E) (t : D'.Transport e D)
    (s : E'.Transport e E) (π : Representation ℂ D.M V) (x : V) :
    (w.actEquiv t s π).symm x = x := rfl

/-- The transported extension on the inducing space. -/
def transportExtension (w : Lift D D) (t : D'.Transport e D) (π : Representation ℂ D.M V)
    (A : (w.act π).Equiv π) :
    Representation.Equiv ((w.transport t t).act (π.comp t.leviEquiv.toMonoidHom))
      (π.comp t.leviEquiv.toMonoidHom) :=
  (w.actEquiv t t π).trans (pullbackEquiv t.leviEquiv.toMonoidHom A)

@[simp] theorem transportExtension_apply (w : Lift D D) (t : D'.Transport e D)
    (π : Representation ℂ D.M V) (A : (w.act π).Equiv π) (x : V) :
    w.transportExtension t π A x = A x := rfl

variable [LocallyCompactSpace G] [LocallyCompactSpace H]

/-- An operator to the Weyl translate on `G`, transported to an operator to the Weyl
translate on `H`. -/
def transportOperator (w : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E)
    (π : Representation ℂ D.M V) (R : (D.ind π).IntertwiningMap (E.ind (w.act π))) :
    (D'.ind (π.comp t.leviEquiv.toMonoidHom)).IntertwiningMap
      (E'.ind ((w.transport t s).act (π.comp t.leviEquiv.toMonoidHom))) :=
  (E'.map (w.actEquiv t s π).symm).comp (t.operator s R)

@[simp] theorem transportOperator_eval (w : Lift D E) (t : D'.Transport e D)
    (s : E'.Transport e E) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (E.ind (w.act π)))
    (f : D'.sections (π.comp t.leviEquiv.toMonoidHom)) (x : H) :
    E'.eval ((w.transport t s).act (π.comp t.leviEquiv.toMonoidHom))
        (w.transportOperator t s π R f) x =
      E.eval (w.act π) (R ((t.ind π).symm f)) (e x) := rfl

/-- The extended self-map transports to the extended self-map of the transported lift, with
the transported operator and extension. -/
theorem selfMap_transport (w : Lift D D) (t : D'.Transport e D) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π))) (A : (w.act π).Equiv π)
    (f : D.sections π) :
    t.ind π (w.selfMap π R A f) =
      (w.transport t t).selfMap (π.comp t.leviEquiv.toMonoidHom)
        (w.transportOperator t t π R) (w.transportExtension t π A) (t.ind π f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change A (D.eval (w.act π) (R f) (e x)) =
    A (D.eval (w.act π) (R ((t.ind π).symm (t.ind π f))) (e x))
  rw [Representation.Equiv.symm_apply_apply]

/-- The same statement as an identity of intertwining maps. -/
theorem selfMap_transport_comp (w : Lift D D) (t : D'.Transport e D)
    (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π))) (A : (w.act π).Equiv π) :
    (t.ind π).toIntertwiningMap.comp (pullbackMap e (w.selfMap π R A)) =
      ((w.transport t t).selfMap (π.comp t.leviEquiv.toMonoidHom)
        (w.transportOperator t t π R) (w.transportExtension t π A)).comp
          (t.ind π).toIntertwiningMap := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  exact w.selfMap_transport t π R A f

end Lift

end Langlands.Endoscopy.GenericIntertwining
