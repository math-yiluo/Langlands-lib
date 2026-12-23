import Langlands.Ngo.Nonstandard.CapTransport
import Langlands.Geometry.Perverse.IntermediateExtension
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Endomorphisms of an intermediate extension and cap transport -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open CategoryTheory Representation

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {J : C ⥤ D} {I : D ⥤ C}

omit [Preadditive C] [Preadditive D] in
private theorem full_mapEnd_bijective (A : C ⥤ D) (h : A.FullyFaithful) (X : C) :
    Function.Bijective (A.mapEnd X) :=
  (End.homEquiv (X := A.obj X)).symm.bijective.comp
    ((h.map_bijective X X).comp (End.homEquiv (X := X)).bijective)

/-- Restriction is bijective on endomorphisms of an object without boundary. -/
theorem intermediate_mapEnd_bijective (ext : IsIntermediateExtension J I)
    (X : C) (hx : NoBoundary J X) : Function.Bijective (J.mapEnd X) := by
  obtain ⟨⟨e⟩, hfull, hfaith, _, realize, _⟩ := ext
  obtain ⟨i⟩ := realize X hx
  let Y := J.obj X
  have hI : Function.Bijective (I.mapEnd Y) :=
    full_mapEnd_bijective I (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful I) Y
  have hIJ := (CategoryTheory.Functor.FullyFaithful.id D).ofIso e.symm
  have hJ : Function.Bijective (J.mapEnd (I.obj Y)) :=
    (Function.Bijective.of_comp_iff _ hI).mp (full_mapEnd_bijective _ hIJ Y)
  apply (Function.Bijective.of_comp_iff' (J.mapIso i).conj.bijective _).mp
  have eq : (J.mapIso i).conj ∘ J.mapEnd X = J.mapEnd (I.obj Y) ∘ i.conj :=
    funext fun f => End.ext (J.map_conj i f).symm
  rw [eq]
  exact hJ.comp i.conj.bijective

variable {F Γ V W M N : Type*} [Field F] [Group Γ] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N]

/-- The induced endomorphism ring map of an additive functor. -/
def additiveMapEnd (A : C ⥤ D) [A.Additive] (X : C) : End X →+* End (A.obj X) :=
  { A.mapEnd X with
    map_zero' := End.ext (A.map_zero X X)
    map_add' := fun f g => End.ext (A.map_add (f := f.asHom) (g := g.asHom)) }

/-- Evaluate endomorphisms in chosen coordinates for an additive functor. -/
def endEvaluation (A : C ⥤ ModuleCat F) [A.Additive] (X : C) (e : A.obj X ≃ₗ[F] M) :
    End X →+* Module.End F M :=
  e.conjRingEquiv.toRingHom.comp <| (ModuleCat.endRingEquiv (A.obj X)).toRingHom.comp
    (additiveMapEnd A X)

theorem endEvaluation_apply (A : C ⥤ ModuleCat F) [A.Additive] (X : C)
    (e : A.obj X ≃ₗ[F] M) (f : End X) (x : M) :
    endEvaluation A X e f x = e ((A.map f.asHom).hom (e.symm x)) := rfl

/-- Unique lifts of intertwining maps give a ring map, even if no
linearity over the coefficient field is assumed for the lift. -/
def liftIntertwiners {R : Type*} [Ring R] (ρ : Representation F Γ M)
    (ev : R →+* Module.End F M)
    (lift : ∀ f : IntertwiningMap ρ ρ, ∃! r, ev r = f.toLinearMap) :
    IntertwiningMap ρ ρ →+* R where
  toFun f := (lift f).choose
  map_zero' := ((lift 0).choose_spec.2 0 (map_zero ev)).symm
  map_one' := ((lift 1).choose_spec.2 1 (map_one ev)).symm
  map_add' f g := by
    symm
    apply (lift (f + g)).choose_spec.2
    rw [map_add, (lift f).choose_spec.1, (lift g).choose_spec.1]
    rfl
  map_mul' f g := by
    symm
    apply (lift (f * g)).choose_spec.2
    rw [map_mul, (lift f).choose_spec.1, (lift g).choose_spec.1]
    rfl

variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Module (ExteriorAlgebra F W) M] [Module (ExteriorAlgebra F V) N]
    [IsScalarTower F (ExteriorAlgebra F W) M]

/-- Extend generic intertwiners uniquely and evaluate on the specialized
stalk. A common lift of each cap then gives the cap transport identity. -/
theorem HasCapTransport.of_intermediate [J.Additive] (ext : IsIntermediateExtension J I)
    (X : C) (hx : NoBoundary J X) (A : D ⥤ ModuleCat F) [A.Additive]
    (B : C ⥤ ModuleCat F) [B.Additive] (e : A.obj (J.obj X) ≃ₗ[F] M) (s : B.obj X ≃ₗ[F] N)
    (ρ : Representation F Γ M) (i : V →ₗ[F] W)
    (full : ∀ f : IntertwiningMap ρ ρ, ∃! t, endEvaluation A (J.obj X) e t = f.toLinearMap)
    (equiv : ∀ (v : V) g x, ρ g (ExteriorAlgebra.ι F (i v) • x) =
      ExteriorAlgebra.ι F (i v) • ρ g x)
    (caps : ∀ v : V, ∃ c : End X,
      (∀ x, endEvaluation A (J.obj X) e (J.mapEnd X c) x = ExteriorAlgebra.ι F (i v) • x) ∧
      ∀ y, endEvaluation B X s c y = ExteriorAlgebra.ι F v • y) : HasCapTransport ρ i N := by
  let ev := (endEvaluation A (J.obj X) e).comp (additiveMapEnd J X)
  have lift (f : IntertwiningMap ρ ρ) : ∃! t, ev t = f.toLinearMap :=
    ((intermediate_mapEnd_bijective ext X hx).existsUnique_iff
      (p := fun t => endEvaluation A (J.obj X) e t = f.toLinearMap)).mp (full f)
  refine ⟨(endEvaluation B X s).comp (liftIntertwiners ρ ev lift), ?_⟩
  intro v
  obtain ⟨c, gen, spec⟩ := caps v
  let L := (Algebra.lsmul F F M (ExteriorAlgebra.ι F (i v))).intertwiningMap_of_isIntertwiningMap
    ρ ρ (fun g x => (equiv v g x).symm)
  have eq : liftIntertwiners ρ ev lift L = c :=
    ((lift L).choose_spec.2 c (LinearMap.ext gen)).symm
  refine ⟨L, fun _ => rfl, ?_⟩
  rw [RingHom.comp_apply, eq]
  exact spec

end Langlands.Ngo.Nonstandard
