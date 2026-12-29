import Langlands.Endoscopy.Cover.AdmissibleSet

/-! # Reductions of admissible signed sets and cover data -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v w z

namespace AdmissibleSet

variable {Γ : Type u} [Group Γ] {R : Type v} {A : Type w} {B : Type z}
  [Finite R] [Finite A] [Finite B]

/-- A surjection commuting with both the Galois action and the free involution.
No condition on character labels is imposed at this level. -/
structure Reduction (D : AdmissibleSet Γ R) (E : AdmissibleSet Γ A) where
  toFun : R → A
  surjective : Function.Surjective toFun
  act : ∀ s a, toFun (D.act s a) = E.act s (toFun a)
  neg : ∀ a, toFun (D.neg a) = E.neg (toFun a)

namespace Reduction

variable {D : AdmissibleSet Γ R} {E : AdmissibleSet Γ A} {H : AdmissibleSet Γ B}

instance : CoeFun (Reduction D E) (fun _ => R → A) := ⟨toFun⟩

/-- Leave the index set unchanged, as for pullback along a map of tori. -/
def id (D : AdmissibleSet Γ R) : Reduction D D :=
  ⟨fun a => a, fun a => ⟨a, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩

/-- Compose two reductions in the direction of the index maps. -/
def comp (g : Reduction E H) (f : Reduction D E) : Reduction D H where
  toFun := g ∘ f
  surjective := g.surjective.comp f.surjective
  act s a := (congrArg g (f.act s a)).trans (g.act s (f a))
  neg a := (congrArg g (f.neg a)).trans (g.neg (f a))

/-- The fibre indexes the sum in (5.4.1) and (5.5.1), counting repeated labels. -/
def fiber (f : Reduction D E) (b : A) : Finset R :=
  (Set.toFinite {a | f a = b}).toFinset

@[simp] theorem mem_fiber (f : Reduction D E) (b : A) (a : R) :
    a ∈ f.fiber b ↔ f a = b := Set.Finite.mem_toFinset _

/-- Pull back the positive set of the gauge, as in Construction 5.4.5. -/
def pullGauge (f : Reduction D E) (p : E.Gauge) : D.Gauge where
  pos := f ⁻¹' p.pos
  flip a := by
    change f (D.neg a) ∈ p.pos ↔ f a ∉ p.pos
    rw [f.neg, p.flip]

end Reduction
end AdmissibleSet

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {R : Type v} {A : Type w} [Finite R] [Finite A]

/-- Equation (5.5.1) on the actual character lattices after extension to `K`.
The signed surjection is in the direction of the map of tori. -/
def IsReduction (D : CoverDatum F K S R) (E : CoverDatum F K T A) (f : S ⟶ T)
    (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet) : Prop :=
  ∀ b, (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ E.label b =
    ∑ a ∈ π.fiber b, D.label a

end CoverDatum
end Langlands.Endoscopy.Cover
