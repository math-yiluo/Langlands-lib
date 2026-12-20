import Langlands.Endoscopy.CoTempered.OneBlock

/-! # Recovering both factors of a self-map in subgroup coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification
open ParabolicModel
universe g r s

variable {G M N : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
  {V : Type r} [AddCommGroup V] [Module ℂ V] {U : Type s} [AddCommGroup U] [Module ℂ U]
  {P : ParabolicModel G M} {Q : ParabolicModel G N}
  {π : Representation ℂ M V} {σ : Representation ℂ N U} {w : P.Lift} {u : Q.Lift}

/-- The same change of values identifies the source and the Weyl translate.
The Levi map in product coordinates can be pulled back before induction. -/
structure LeviCoordinates (π : Representation ℂ M V) (w : P.Lift)
    (σ : Representation ℂ N U) (u : Q.Lift) where
  value : V ≃ₗ[ℂ] U
  source : (P.ind π).Equiv (Q.ind σ)
  target : (P.ind (π.comp w.act.symm.toMonoidHom)).Equiv
    (Q.ind (σ.comp u.act.symm.toMonoidHom))
  eval : ∀ f z, (source f).1.1 z = value (f.1.1 z)
  translatedEval : ∀ f z, (target f).1.1 z = value (f.1.1 z)
  pull : Representation.Equiv (σ.comp u.act.symm.toMonoidHom) σ →
    Representation.Equiv (π.comp w.act.symm.toMonoidHom) π
  pull_apply : ∀ e v, value (pull e v) = e (value v)

namespace LeviCoordinates

omit [IsTopologicalGroup G] in
theorem lift_eq {v : P.Lift} (h : w.rep = v.rep) : w = v := by
  have hact : w.act = v.act := by
    ext m
    have hh : P.lift (w.act m) = P.lift (v.act m) := by
      apply Subtype.ext
      rw [w.acts, v.acts, h]
    exact (show Function.LeftInverse P.project P.lift from P.section_eq).injective hh
  cases w
  cases v
  congr

/-- Construct the two induced identifications from the single change of
Levi coordinates, a map of inducing representations and equality of lifts
in the ambient group. -/
def ofReindex (e : M ≃ₜ* N) (T : π.Equiv (σ.comp e.toMonoidHom))
    (h : Q = P.reindex e) (hw : u.rep = w.rep) : LeviCoordinates π w σ u := by
  subst Q
  have heq : u = w.reindex e := lift_eq hw
  subst u
  refine ⟨T.toLinearEquiv, indReindex e σ T P,
    indReindex e _ (translated e σ T w) P, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro a
    let a' : Representation.Equiv ((σ.comp (w.reindex e).act.symm.toMonoidHom).comp e.toMonoidHom)
        (σ.comp e.toMonoidHom) := Representation.Equiv.mk a.toLinearEquiv
          (fun m => a.isIntertwining' (e m))
    exact ((translated e σ T w).trans a').trans T.symm
  · intro a v
    exact T.toLinearEquiv.apply_symm_apply (a (T v))

variable (C : LeviCoordinates π w σ u) (A : Operator σ u)

/-- Express the normalized map by conjugating on the two different induced
spaces, then pull back the Levi extension on the inducing space. -/
def operator : Operator π w where
  normalized := C.target.symm.toIntertwiningMap.comp
    (A.normalized.comp C.source.toIntertwiningMap)
  extension := C.pull A.extension

theorem normalized (f) :
    C.target ((C.operator A).normalized f) = A.normalized (C.source f) :=
  C.target.toLinearEquiv.apply_symm_apply _

theorem injective_iff : Function.Injective (C.operator A).normalized ↔
    Function.Injective A.normalized := by
  constructor
  · intro hi x y hxy
    obtain ⟨x, rfl⟩ := C.source.toLinearEquiv.surjective x
    obtain ⟨y, rfl⟩ := C.source.toLinearEquiv.surjective y
    apply congrArg C.source.toLinearEquiv
    apply hi
    apply C.target.toLinearEquiv.injective
    exact (C.normalized A x).trans (hxy.trans (C.normalized A y).symm)
  · intro hi x y hxy
    apply C.source.toLinearEquiv.injective
    apply hi
    exact (C.normalized A x).symm.trans ((congrArg C.target.toLinearEquiv hxy).trans
      (C.normalized A y))

/-- Induce the Levi extension alone, on arbitrary translated sections. -/
def identify : (P.ind (π.comp w.act.symm.toMonoidHom)).Equiv (P.ind π) :=
  Induction.smoothInducedEquiv P.P (twistEquiv P.half.toMonoidHom
    (Representation.Equiv.mk (C.operator A).extension.toLinearEquiv
      (fun p => (C.operator A).extension.isIntertwining' (P.project p))))

theorem identify_eval (f) (z : G) :
    (C.source (C.identify A f)).1.1 z = A.extension ((C.target f).1.1 z) := by
  rw [C.eval, C.translatedEval]
  exact C.pull_apply A.extension _

theorem selfMap (f) : C.source ((C.operator A).selfMap f) = A.selfMap (C.source f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  change (C.source (C.identify A ((C.operator A).normalized f))).1.1 z =
    A.extension ((A.normalized (C.source f)).1.1 z)
  rw [C.identify_eval, C.normalized]

end LeviCoordinates
end Langlands.Endoscopy.CoTempered.MainDiagram
