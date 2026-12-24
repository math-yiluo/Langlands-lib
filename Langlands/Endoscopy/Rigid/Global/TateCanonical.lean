import Langlands.Endoscopy.Rigid.Global.TateInfinite
import Langlands.Endoscopy.Rigid.Global.TateUniqueness

/-! # The finite rigid class attached to arithmetic fundamental classes

Kaletha, *Global rigid inner forms*, §§3.1, 3.3. Characterize the finite
class using the simultaneous lift in the full idèle diagram.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois GaloisCohomology ClassFieldTheory.Global

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

namespace Index

attribute [local instance] relativeIdeleClassAction localIdeleAction localClassAction

/-- The fundamental idèle cocycle at a chosen lift, including the infinite places. -/
def tateLocal : (v : Place F) → i.LocalIdeleCocycle ι v
  | .inl v => i.tateInfinite ι v
  | .inr v => i.tateFinite ι v

/-- The archimedean comparison needed at this level. -/
def InfiniteCompatibility : Prop :=
  ∀ (v : InfinitePlace F) (hv : Sum.inl v ∈ i.places),
    (restrictGlobal (ι := ι) (i := i) ⟨.inl v, hv⟩ i.tateGlobal).cohomologyClass =
      (projectLocal (ι := ι) (i := i) ⟨.inl v, hv⟩ (i.tateInfinite ι v)).cohomologyClass

theorem infiniteCompatibility_of_real (hr : RealFundamentalClassStatement.{u}) :
    i.InfiniteCompatibility ι := fun v => i.tateInfinite_compatible ι v hr

private theorem trivial_class {D A : Type u} [Group D] [CommGroup A] [MulDistribMulAction D A]
    (h : ∀ d : D, d = 1) (c d : NormalizedTwoCocycle D A) :
    c.cohomologyClass = d.cohomologyClass := by
  refine NormalizedTwoCocycle.cohomologyClass_eq_of_cochain c d (fun _ => 1) ?_
  intro g k
  simp only [h g, c.one_left, d.one_left, one_smul, one_mul]

theorem infiniteCompatibility_of_complex (hc : ∀ v : InfinitePlace F, v.IsComplex) :
    i.InfiniteCompatibility ι := by
  intro v hv
  apply trivial_class
  intro d
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective d
  have h : σ = 1 := eq_one_of_isComplex v (hc v) σ
  rw [h]
  rfl

/-- The global fundamental cocycle and the family of local ones with compatibility. -/
def fundamentalComponents (h : i.InfiniteCompatibility ι) : i.TateComponents ι where
  global := i.tateGlobal
  atLift v := i.tateLocal ι v.val
  compatible v := by
    rcases v with ⟨v | v, hv⟩
    · exact h v hv
    · exact i.tateFinite_compatible ι v hv

variable {ι i}

/-- Prescribed arithmetic classes in the global and local components of Tate's diagram. -/
def TateCocycle.IsFundamental (c : i.TateCocycle ι) : Prop :=
  (∀ b, (c.globalComponent b).cohomologyClass = tateFamily F i.field) ∧
    ∀ v, (c.localComponent v).cohomologyClass = (i.tateLocal ι v.val).cohomologyClass

theorem fundamentalComponents_spec (h : i.InfiniteCompatibility ι) :
    (i.fundamentalComponents ι h).lift.IsFundamental := by
  constructor
  · intro b
    rw [TateComponents.lift_global]
    exact i.tateGlobal_spec
  · exact (i.fundamentalComponents ι h).lift_local

theorem TateCocycle.IsFundamental.class_eq {c d : i.TateCocycle ι}
    (hc : c.IsFundamental) (hd : d.IsFundamental) (b : i.PlacesAbove ι) :
    c.cohomologyClass = d.cohomologyClass :=
  TateCocycle.class_eq_of_components ((hc.1 b).trans (hd.1 b).symm)
    (fun v => (hc.2 v).trans (hd.2 v).symm)

end Index

variable {ι i}

/-- The finite rigid class is obtained from a simultaneous fundamental cocycle. -/
def LevelH2.IsDistinguished (hi : i.Admissible ι) (x : LevelH2 ι i) : Prop :=
  ∃ c : i.TateCocycle ι, c.IsFundamental ∧ c.finiteClass hi = x

theorem LevelH2.IsDistinguished.unique {hi : i.Admissible ι} {x y : LevelH2 ι i}
    (hx : x.IsDistinguished hi) (hy : y.IsDistinguished hi) : x = y := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact Index.TateCocycle.finiteClass_congr hi
    (hc.class_eq hd (Classical.choice hi.nonempty_places))

/-- The finite rigid class from the arithmetic fundamental classes at this index. -/
def Index.distinguishedClass (hi : i.Admissible ι) (h : i.InfiniteCompatibility ι) :
    LevelH2 ι i := (i.fundamentalComponents ι h).finiteClass hi

theorem Index.distinguishedClass_spec (hi : i.Admissible ι) (h : i.InfiniteCompatibility ι) :
    (distinguishedClass hi h).IsDistinguished hi :=
  ⟨_, fundamentalComponents_spec h, rfl⟩

theorem LevelH2.existsUnique_distinguished (hi : i.Admissible ι) (h : i.InfiniteCompatibility ι) :
    ∃! x : LevelH2 ι i, x.IsDistinguished hi :=
  ⟨_, Index.distinguishedClass_spec hi h, fun _ hx => hx.unique (Index.distinguishedClass_spec hi h)⟩

end Langlands.Endoscopy.Rigid.Global
