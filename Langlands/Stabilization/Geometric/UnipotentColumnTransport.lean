import Langlands.Stabilization.Geometric.UnipotentRestrictionColumns

/-! # Transport from restriction columns and local rows -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

attribute [local instance] OrbitalLevis.enumerate

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace StableLevel

variable (R : StableLevel A p S)

/-- Added-place transfer row before restricting to coefficient support. -/
def indexRow : R.SourceIndex → BoundedRow.{u}
  | .inl x => R.X.full.boundedRow (R.X.full.P.unramifiedOrbital R.X.unit)
      (R.X.full.indexFactors x).2
  | .inr ⟨i,x⟩ => (R.X.sub i).boundedRow (R.X.r i) ((R.X.sub i).indexFactors x).2

/-- Stable integral on an unrestricted residual index. -/
def indexStableIntegral (x : {a // R.IsResidual a}) : ℂ :=
  match x.val with
  | .inl a => R.X.full.I.stableUnramifiedOrbital R.X.unit (R.X.full.indexFactors a).2
  | .inr ⟨i,a⟩ => R.s i ((R.X.sub i).indexFactors a).2

variable {R} (N : R.Sources)

theorem Sources.realize_row (a : R.SourceIndex) (hn) :
    R.boundedRow (N.realize a hn) = R.indexRow a := by
  rcases a with (a | j) | ⟨i,a | j⟩ <;> rfl

theorem Sources.realize_integral (a : R.SourceIndex) (hn) :
    R.Q.integral (N.realize a hn) = (R.indexRow a).value := by
  rw [← R.value_eq, N.realize_row]

theorem Sources.realize_stable (a : {i // R.IsResidual i}) (hn) :
    R.stableIntegral (N.realizeResidual a hn) = R.indexStableIntegral a := by
  rcases a with ⟨(a | j) | ⟨i,a | j⟩,h⟩ <;> rfl

end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

def indexStable : H.FlagIndex R K → ℂ
  | .inl ⟨e,a⟩ => (K e).indexStableIntegral a
  | .inr a => R.indexStableIntegral a.val

variable {H R K} {L : H.Sources R K}

theorem Sources.realize_stable (L : H.Sources R K) (a : H.FlagIndex R K) (hn) :
    H.flagIntegral R K (L.realizeFlag a hn) = H.indexStable R K a := by
  rcases a with ⟨e,a⟩ | a
  · exact (L.aux e).realize_stable a hn
  · exact L.base.realize_stable a.val hn

namespace SourceGeometry

variable (D : SourceGeometry X L) (q : FinitePlace F)

/-- Entry comparisons on unrestricted indices, allowing ramification or
vanishing at the added place for indices outside the parametrizations. -/
structure Columns : Prop where
  product : ∀ m i j, R.column (D.product ⟨m,i⟩) j =
    R.column (D.product ⟨m,D.E.productBase m.1⟩) j
  flag : ∀ z i j, H.flagColumn R K (D.flag ⟨z,i⟩) j =
    R.column (D.product ⟨z.1,D.E.productBase z.1.1⟩) j
  outsideProduct : ∀ a, a ∉ Set.range D.product →
    Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ ∀ j, R.column a j = 0
  outsideFlag : ∀ a, a ∉ Set.range D.flag →
    H.indexStable R K a = 0 ∨ ∀ j, H.flagColumn R K a j = 0

variable {q D} (J : D.Columns q) (hrec : CoefficientRecursionStatement.{u,v,w,r})

omit [DecidableEq (Place F)] in
private theorem zero_of_entries {x : A.D.U p} (h : ∀ j, (A.D.B p).repr x j = 0) :
    ∀ f, x.val f = 0 := by
  have hx : x = 0 := by
    apply (A.D.B p).repr.injective
    rw [map_zero]
    exact Finsupp.ext h
  rw [hx]
  exact fun _ => rfl

include J in
theorem Columns.omitProduct (h : ∀ x, R.Q.StableSource x) (x : R.Q.Term)
    (hx : (D.sources.orbits hrec).orbit x = none) :
    Nonempty (RamifiedIntegral q (R.Q.integral x)) ∨ ∀ f, (R.Q.image x).val f = 0 := by
  obtain ⟨⟨a,ha⟩,he⟩ := (L.base.equiv h).surjective x
  change L.base.realize a ha = x at he
  subst x
  rcases J.outsideProduct a ((D.omitted_product hrec a ha).mp hx) with hr | hz
  · exact .inl (by rw [L.base.realize_integral]; exact hr)
  · exact .inr (zero_of_entries (by rw [L.base.image_column]; exact hz))

include J in
theorem Columns.omitFlag (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x)
    (y : H.Flag R K) (hy : (D.sources.orbits hrec).flag y = none) :
    H.flagIntegral R K y = 0 ∨ ∀ f, (H.flagImage R K y).val f = 0 := by
  obtain ⟨a,ha,rfl⟩ := L.exists_flagIndex h hk y
  rcases J.outsideFlag a ((D.omitted_flag hrec a ha).mp hy) with hr | hz
  · exact .inl ((L.realize_stable a ha).trans hr)
  · exact .inr (zero_of_entries fun j => (L.image_flagColumn a ha j).trans (hz j))

include J in
theorem Columns.product_image (x : R.Q.Term) (b : D.sources.E.Class)
    (hx : (D.sources.orbits hrec).orbit x = some b) :
    R.Q.image x = R.Q.image ((D.sources.orbits hrec).rep b) := by
  obtain ⟨i,rfl⟩ := (FlagOrbits.index_eq_some (D.sources.terms hrec) (x := x) (b := b)).mp hx
  apply (A.D.B p).repr.injective
  refine (L.base.image_column _ (D.sources.product_nonzero hrec ⟨b,i⟩)).trans ?_
  refine Eq.trans ?_ (L.base.image_column _
    (D.sources.product_nonzero hrec ⟨b,D.sources.E.productBase b⟩)).symm
  exact Finsupp.ext (J.product b.val i)

include J in
theorem Columns.flag_image (y : H.Flag R K) (z : D.sources.E.Extension)
    (hy : (D.sources.orbits hrec).flag y = some z) :
    H.flagImage R K y = R.Q.image ((D.sources.orbits hrec).rep z.1) := by
  obtain ⟨i,rfl⟩ := (FlagOrbits.index_eq_some (D.sources.lifts hrec) (x := y) (b := z)).mp hy
  apply (A.D.B p).repr.injective
  refine Eq.trans ?_ (L.base.image_column _
    (D.sources.product_nonzero hrec ⟨z.1,D.sources.E.productBase z.1⟩)).symm
  exact Finsupp.ext fun j => (L.image_flagColumn _
    (D.sources.flag_nonzero hrec ⟨z,i⟩) j).trans (J.flag (D.extensionsInclusion z) i j)

variable (D q)

/-- Permutation of the bounded classes of product rows over each label orbit. -/
structure Rows where
  reindex : ∀ m i, (R.indexRow (D.product ⟨m,i⟩)).Reindex
    (R.indexRow (D.product ⟨m,D.E.productBase m.1⟩))

variable {D q}

include hrec in
theorem Rows.integral (W : D.Rows) (x : R.Q.Term) (b : D.sources.E.Class)
    (hx : (D.sources.orbits hrec).orbit x = some b) :
    R.Q.integral x = R.Q.integral ((D.sources.orbits hrec).rep b) := by
  obtain ⟨i,rfl⟩ := (FlagOrbits.index_eq_some (D.sources.terms hrec) (x := x) (b := b)).mp hx
  refine (L.base.realize_integral _ (D.sources.product_nonzero hrec ⟨b,i⟩)).trans ?_
  refine Eq.trans ?_ (L.base.realize_integral _
    (D.sources.product_nonzero hrec ⟨b,D.sources.E.productBase b⟩)).symm
  exact (W.reindex b.val i).value_eq

/-- Reconstruct the transport by comparing coordinates at the original
places, and summing the identified classes at the added place. -/
def transport (D : SourceGeometry X L) (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x)
    (J : D.Columns q) (W : D.Rows)
    (added : ∀ b, (D.sources.orbits hrec).LocalExtensions q R.boundedRow (H.flagIntegral R K) b
      (fun g => (D.sources.counts hrec b g).labels)) : H.Transport R K q where
  P := D.sources.orbits hrec
  labels b g := (D.sources.counts hrec b g).labels
  extra b := (added b).atPlace (R.value_eq _)
  source b := L.base.label h ((D.sources.orbits hrec).rep b)
  value b f := (R.Q.image ((D.sources.orbits hrec).rep b)).val f
  stableIntegral z := H.flagIntegral R K ((D.sources.orbits hrec).lift z)
  omitProduct := J.omitProduct hrec h
  omitFlag := J.omitFlag hrec h hk
  product x b hx := ⟨(L.base.coeff h x).trans
      ((D.sources.related_product hrec h x b hx).coeff_eq X hrec),
    (W.integral hrec x b hx).trans ((added b).atPlace (R.value_eq _)).transferred.symm,
    fun f => congrArg (fun a : A.D.U p => a.val f) (J.product_image hrec x b hx)⟩
  flag y z hy := ⟨(L.flagCoeff h hk y).trans
      ((D.sources.related_flag hrec h hk y z hy).coeff_eq X hrec),
    (added z.1).stable_eq (g := z.2) hy,
    fun f => congrArg (fun a : A.D.U p => a.val f) (J.flag_image hrec y z hy)⟩

end SourceGeometry
end IdentityAuxiliaries
end Langlands.Stabilization.Geometric.CoefficientCase
