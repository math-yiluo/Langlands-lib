import Langlands.Stabilization.Geometric.UnipotentColumnTransport

/-! # Bounded classes and extensions before taking coefficient support -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

namespace BoundedRow.Reindex

variable {B C : BoundedRow.{u}} {D : BoundedRow.{v}}

/-- Compare two rows computed from the same local classes. -/
def compare (e : D.Reindex B) (f : D.Reindex C) : B.Reindex C where
  index := e.index.symm.trans f.index
  factor k := by
    have h := (e.factor (e.index.symm k)).symm.trans (f.factor (e.index.symm k))
    rw [Equiv.apply_symm_apply] at h
    exact h
  orbital k := by
    have h := (e.orbital (e.index.symm k)).symm.trans (f.orbital (e.index.symm k))
    rw [Equiv.apply_symm_apply] at h
    exact h

end BoundedRow.Reindex

namespace CoefficientCase

attribute [local instance] OrbitalLevis.enumerate

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace StableLevel

variable (R : StableLevel A p S) (a : R.SourceIndex)

theorem mem_indexRow (k : (R.indexRow a).classes) :
    k ∈ (R.indexRow a).support ↔ (R.indexRow a).factor k ≠ 0 := by
  rcases a with a | ⟨i,a⟩ <;> exact Finsupp.mem_support_iff

/-- A bijection on all bounded classes restricts to the two finite
supports by invariance of the normalized transfer factors. -/
def classReindex {M : UnramifiedLeviSplitting.{u,u,u}} {W : Finset M.Place}
    (L : M.Levi) (l : M.endoClasses W) (e : M.classes W ≃ (R.indexRow a).classes)
    (factor : ∀ k, M.transferFactor W l k = (R.indexRow a).factor (e k))
    (orbital : ∀ k, M.weighted L W k = (R.indexRow a).orbital (e k)) :
    (M.boundedRow L W l).Reindex (R.indexRow a) where
  index := e.subtypeEquiv fun k => by
    change k ∈ (M.transferFactor_finite W l).toFinset ↔ _
    rw [Set.Finite.mem_toFinset, Function.mem_support, factor, R.mem_indexRow]
  factor k := factor k.val
  orbital k := orbital k.val

/-- An omitted product can use the same comparison of bounded classes
when the underlying datum ramifies at the added place. -/
def ramifiedIntegral (q : FinitePlace F) {M : UnramifiedLeviSplitting.{u,u,u}}
    (place : M.Place ↪ FinitePlace F) (v : M.Place) (hv : place v = q)
    (L : M.Levi) (l : M.endoClasses {v}) (I : M.SingleInputs L v) (h : I.ramified)
    (e : M.classes {v} ≃ (R.indexRow a).classes)
    (factor : ∀ k, M.transferFactor {v} l k = (R.indexRow a).factor (e k))
    (orbital : ∀ k, M.weighted L {v} k = (R.indexRow a).orbital (e k)) :
    RamifiedIntegral q (R.indexRow a).value where
  model := M
  place := place
  v := v
  at_q := hv
  ambient := L
  element := l
  inputs := I
  ramified := h
  transferred := (M.transferred_eq_value _ _ _).trans
    (R.classReindex a L l e factor orbital).value_eq

end StableLevel

namespace IdentityAuxiliaries.SourceGeometry

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    (D : SourceGeometry X L) (q : FinitePlace F)

/-- One local datum for a class of Levi data. The stable labels may run
over an infinite set. The individual extensions of the datum are grouped
by their orbits under the outer automorphisms. -/
structure ExtensionClasses (b : D.E.Class) where
  U : UnramifiedLeviSystem.{u,u,u}
  pair : U.Pair
  datum : U.Datum pair
  M : U.LocalModel.{u,u,u,u,u,u} pair datum
  place : M.model.Place ↪ FinitePlace F
  v : M.model.Place
  at_q : place v = q
  single : M.places = {v}
  element : D.I b → M.model.endoClasses M.places
  classes : ∀ l : D.I b, ∀ i : D.E.Product b,
    M.model.classes M.places ≃ (R.indexRow (D.product ⟨⟨b,l⟩,i⟩)).classes
  factor : ∀ l i k, M.model.transferFactor M.places (element l) k =
    (R.indexRow (D.product ⟨⟨b,l⟩,i⟩)).factor (classes l i k)
  orbital : ∀ l i k, M.model.weighted M.top M.places k =
    (R.indexRow (D.product ⟨⟨b,l⟩,i⟩)).orbital (classes l i k)
  classify : U.Ext pair datum → D.E.Over b
  identify : ∀ g, (D.E.pair b g).extensions.space ≃ U.Ext pair datum
  orbit : ∀ g x, x ∈ MulAction.orbit (D.E.pair b g).extensions.group
    (D.E.pair b g).extensions.point ↔ classify (identify g x) = g
  coefficient : ∀ e, U.coeff pair datum e =
    ((D.E.pair b (classify e)).centerR : ℂ) / (D.E.pair b (classify e)).centerG
  stable : ∀ e l i, U.stableFunction (U.target pair datum e)
    (U.transport pair datum e (M.toDatum (element l))) =
    H.indexStable R K (D.flag ⟨⟨⟨b,l⟩,classify e⟩,i⟩)

namespace ExtensionClasses

variable {D q} {b : D.E.Class} (T : D.ExtensionClasses q b)

def reindex (l : D.I b) (i : D.E.Product b) :
    (T.M.model.boundedRow T.M.top T.M.places (T.element l)).Reindex
      (R.indexRow (D.product ⟨⟨b,l⟩,i⟩)) :=
  R.classReindex _ _ _ (T.classes l i) (T.factor l i) (T.orbital l i)

/-- Disjoint union of the marked extension orbits. -/
def extensions : (Σ g, (D.E.pair b g).extensions.Orbit) ≃ T.U.Ext T.pair T.datum :=
  (Equiv.sigmaCongrRight (fun g => (T.identify g).subtypeEquiv (T.orbit g))).trans
    (Equiv.sigmaFiberEquiv T.classify)

theorem classify_extensions (g : D.E.Over b) (i : (D.E.pair b g).extensions.Orbit) :
    T.classify (T.extensions ⟨g,i⟩) = g := (T.orbit g i.val).mp i.property

theorem stable_of_classify (e : T.U.Ext T.pair T.datum) {g : D.E.Over b}
    (he : T.classify e = g) (l : D.I b) (i : D.E.Flag ⟨b,g⟩) :
    T.U.stableFunction (T.U.target T.pair T.datum e)
      (T.U.transport T.pair T.datum e (T.M.toDatum (T.element l))) =
      H.indexStable R K (D.flag ⟨⟨⟨b,l⟩,g⟩,i⟩) := by
  subst g
  exact T.stable e l i

end ExtensionClasses

variable {D q} (T : ∀ b, D.ExtensionClasses q b)

def rowsOfClasses : D.Rows where
  reindex m i := ((T m.1).reindex m.2 i).compare ((T m.1).reindex m.2 (D.E.productBase m.1))

/-- Pass to a nonzero source, keeping the local datum fixed across
all of its flags. -/
def addedOfClasses (hrec : CoefficientRecursionStatement.{u,v,w,r}) (b : D.sources.E.Class) :
    (D.sources.orbits hrec).LocalExtensions q R.boundedRow (H.flagIntegral R K) b
      (fun g => (D.sources.counts hrec b g).labels) := by
  let N := T b.val.1
  refine {
    U := N.U
    pair := N.pair
    datum := N.datum
    M := N.M
    place := N.place
    v := N.v
    at_q := N.at_q
    single := N.single
    element := N.element b.val.2
    classes := ?_
    ext := N.extensions
    coeff := ?_
    stable := ?_
  }
  · change _root_.Langlands.Stabilization.Geometric.BoundedRow.Reindex _
      (R.boundedRow (L.base.realize _
        (D.sources.product_nonzero hrec ⟨b,D.sources.E.productBase b⟩)))
    rw [L.base.realize_row]
    exact N.reindex b.val.2 (D.E.productBase b.val.1)
  · intro g i
    exact (N.coefficient _).trans (congrArg (fun d => (D.E.pair b.val.1 d).extensionCoefficient)
      (N.classify_extensions g i))
  · intro g i y hy
    obtain ⟨j,rfl⟩ := (FlagOrbits.index_eq_some (D.sources.lifts hrec)
      (x := y) (b := ⟨b,g⟩)).mp hy
    exact (N.stable_of_classify _ (N.classify_extensions g i) b.val.2 j).trans
      (L.realize_stable _ (D.sources.flag_nonzero hrec ⟨⟨b,g⟩,j⟩)).symm

end IdentityAuxiliaries.SourceGeometry
end CoefficientCase
end Langlands.Stabilization.Geometric
