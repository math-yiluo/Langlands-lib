import Langlands.Stabilization.Geometric.UnipotentFlagComparison
import Langlands.Stabilization.Geometric.UnramifiedLeviTransfer

/-! # Comparing added-place transfer rows on bounded classes -/

noncomputable section

open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r t s

namespace Langlands.Stabilization.Geometric

/-- Keep both functions on the actual class support of a transfer row. -/
structure BoundedRow where
  classes : Type u
  support : Finset classes
  factor : classes → ℂ
  orbital : classes → ℂ

namespace BoundedRow

variable (R : BoundedRow.{u}) (T : BoundedRow.{v})

def entries : Multiset (ℂ × ℂ) := R.support.val.map fun k => (R.factor k, R.orbital k)

def value : ℂ := (R.entries.map fun z => z.1 * z.2).sum

structure Reindex where
  index : ↥R.support ≃ ↥T.support
  factor : ∀ k, R.factor k.val = T.factor (index k).val
  orbital : ∀ k, R.orbital k.val = T.orbital (index k).val

private theorem entries_eq_map : R.entries =
    (Finset.univ : Finset ↥R.support).val.map fun k => (R.factor k.val, R.orbital k.val) := by
  exact (Multiset.attach_map_val' R.support.val (fun k => (R.factor k, R.orbital k))).symm

variable {R T}

theorem Reindex.entries_eq (e : R.Reindex T) : R.entries = T.entries := by
  rw [entries_eq_map, entries_eq_map, ← Multiset.map_univ_val_equiv e.index, Multiset.map_map]
  congr 1
  funext k
  exact Prod.ext (e.factor k) (e.orbital k)

theorem Reindex.value_eq (e : R.Reindex T) : R.value = T.value := by
  rw [value, value, e.entries_eq]

end BoundedRow

namespace UnramifiedLeviSplitting

variable (M : UnramifiedLeviSplitting.{u,v,w}) (L : M.Levi) (W : Finset M.Place)
    (l : M.endoClasses W)

def boundedRow : BoundedRow.{w} where
  classes := M.classes W
  support := (M.transferFactor_finite W l).toFinset
  factor := M.transferFactor W l
  orbital := M.weighted L W

theorem transferred_eq_value : M.transferred L W l = (M.boundedRow L W l).value := by
  unfold transferred
  rw [finsum_eq_sum_of_support_subset _ (s := (M.transferFactor_finite W l).toFinset),
    BoundedRow.value, BoundedRow.entries, Multiset.map_map]
  · rfl
  · intro k hk
    exact (Set.Finite.mem_toFinset _).mpr (left_ne_zero_of_mul hk)

end UnramifiedLeviSplitting

namespace CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

def Enlargement.boundedRow (Y : A.Enlargement S) (a : A.Z.unramifiedClasses A.V S → ℂ)
    (l : Y.I.Stable) : BoundedRow.{u} where
  classes := A.Z.unramifiedClasses A.V S
  support := (Y.I.transferRow l).support
  factor := Y.I.transferRow l
  orbital := a

namespace StableLevel

variable (R : StableLevel A p S)

def boundedRow : R.Q.Term → BoundedRow.{u}
  | .inl x => R.X.full.boundedRow (R.X.full.P.unramifiedOrbital R.X.unit) (R.X.full.factors x).2
  | .inr ⟨i,x⟩ => (R.X.sub i).boundedRow (R.X.r i) ((R.X.sub i).factors x).2

theorem entries_eq (x : R.Q.Term) : (R.boundedRow x).entries = R.rowEntries x := by
  rcases x with x | ⟨i,x⟩ <;> rfl

theorem value_eq (x : R.Q.Term) : (R.boundedRow x).value = R.Q.integral x := by
  rw [BoundedRow.value, R.entries_eq, R.integral_eq_sum]

theorem rows_eq {x y : R.Q.Term} (e : (R.boundedRow x).Reindex (R.boundedRow y)) :
    R.rowEntries x = R.rowEntries y := by
  rw [← R.entries_eq, ← R.entries_eq, e.entries_eq]

end StableLevel
end CoefficientCase

namespace FlagOrbits

attribute [local instance] finite overFinite

variable {F : Type u} [Field F] {X : Type t} {Y : Type s}
    {a : X → ℂ} {d : Y → ℂ} (P : FlagOrbits X Y)
    (q : FinitePlace F) (row : X → BoundedRow.{u}) (z : Y → ℂ)
    (b : P.Orbit) (L : ∀ g, P.FibreLabels.{t,s,u} a d b g)

/-- A singleton local model with a labelling of each individual extension.
All flags over the same orbit use the stable function at the transported
class for each of those extensions. -/
structure LocalExtensions where
  U : UnramifiedLeviSystem.{u,u,u}
  pair : U.Pair
  datum : U.Datum pair
  M : U.LocalModel.{u,u,u,u,u,u} pair datum
  place : M.model.Place ↪ FinitePlace F
  v : M.model.Place
  at_q : place v = q
  single : M.places = {v}
  element : M.model.endoClasses M.places
  classes : (M.model.boundedRow M.top M.places element).Reindex (row (P.rep b))
  ext : (Σ g, (L g).pair.extensions.Orbit) ≃ U.Ext pair datum
  coeff : ∀ g i, U.coeff pair datum (ext ⟨g,i⟩) = (L g).pair.extensionCoefficient
  stable : ∀ g i y, P.flag y = some ⟨b,g⟩ →
    U.stableFunction (U.target pair datum (ext ⟨g,i⟩))
      (U.transport pair datum (ext ⟨g,i⟩) (M.toDatum element)) = z y

namespace LocalExtensions

variable {P q row z b L} (E : P.LocalExtensions q row z b L)

include E in
theorem stable_eq {y : Y} {g : P.Over b} (hy : P.flag y = some ⟨b,g⟩) :
    z y = z (P.lift ⟨b,g⟩) := by
  let i : (L g).pair.extensions.Orbit := ⟨_, MulAction.mem_orbit_self _⟩
  exact (E.stable g i y hy).symm.trans (E.stable g i _ (P.flag_lift _))

theorem endoscopic_eq :
    E.M.model.endoscopic E.M.top E.M.places E.element =
      ∑ g, (P.iota b g : ℂ) * z (P.lift ⟨b,g⟩) := by
  let finiteOrbit (g : P.Over b) : Finite (L g).pair.extensions.Orbit :=
    Finite.of_injective (fun i => E.ext ⟨g,i⟩)
      (E.ext.injective.comp (Function.Embedding.sigmaMk g).injective)
  let enum (g : P.Over b) : Fintype (L g).pair.extensions.Orbit := Fintype.ofFinite _
  rw [E.M.endoscopic_eq, UnramifiedLeviSystem.endoscopicExpression,
    ← Equiv.sum_comp E.ext, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro g _
  calc
    _ = ∑ _i : (L g).pair.extensions.Orbit,
        (L g).pair.extensionCoefficient * z (P.lift ⟨b,g⟩) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [E.coeff, E.stable g i _ (P.flag_lift _)]
    _ = _ := by
      rw [(L g).extensionWeight, Nat.card_eq_fintype_card, mul_assoc]
      simp

private theorem replace_set (M : UnramifiedLeviSplitting.{u,u,u}) (B : M.Levi)
    {W W' : Finset M.Place} (h : W = W') (l : M.endoClasses W) :
    ∃ l' : M.endoClasses W', M.transferred B W' l' = M.transferred B W l ∧
      M.endoscopic B W' l' = M.endoscopic B W l := by
  subst W'
  exact ⟨l,rfl,rfl⟩

/-- The local comparison used in the flag sum, with the transferred side
computed from the actual class row of the product representative. -/
def atPlace {r : X → ℂ} (hr : (row (P.rep b)).value = r (P.rep b)) :
    P.AtPlace q r z b := by
  let h := replace_set E.M.model E.M.top E.single E.element
  exact {
    model := E.M.model
    place := E.place
    v := E.v
    at_q := E.at_q
    ambient := E.M.top
    element := h.choose
    inputs := E.M.inputs _ _
    transferred := h.choose_spec.1.trans ((E.M.model.transferred_eq_value _ _ _).trans
      (E.classes.value_eq.trans hr))
    endoscopic := h.choose_spec.2.trans E.endoscopic_eq
  }

end LocalExtensions
end FlagOrbits

end Langlands.Stabilization.Geometric
