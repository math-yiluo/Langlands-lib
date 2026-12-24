import Langlands.Stabilization.Geometric.UnipotentSourceIndices
import Langlands.Stabilization.Geometric.UnipotentOrbitCoordinates

/-! # Transport of nonvanishing along the two families of Levi sources -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

def Enlargement.indexWeight (Y : A.Enlargement S) {a : A.ζ.Part S} :
    Y.SourceIndex a → ℂ
  | .inl x => Y.C.weight x.val
  | .inr _ => 1

namespace StableLevel

variable (R : StableLevel A p S)

def indexOrders : R.SourceIndex → ℕ × ℕ
  | .inl _ => (R.W.ambient, R.W.ambient)
  | .inr ⟨i,_⟩ => (R.W.levi i, R.W.ambient)

def indexWeight : R.SourceIndex → ℂ
  | .inl x => R.X.full.indexWeight x
  | .inr ⟨i,x⟩ => (R.X.sub i).indexWeight x

abbrev ResidualIndex := {a : R.SourceIndex // R.IsResidual a}

namespace Sources

variable {R} (L : R.Sources)

theorem orders_realize (a : R.SourceIndex) (hn) :
    R.orders (L.realize a hn) = R.indexOrders a := by
  rcases a with a | ⟨i,a⟩ <;> rfl

theorem weight_realize (a : R.SourceIndex) (hn) :
    R.endoscopicWeight (L.realize a hn) = R.indexWeight a := by
  rcases a with (a | j) | ⟨i,a | j⟩ <;> rfl

def realizeResidual (a : R.ResidualIndex) (hn : (L.indexLabel a.val).coeff ≠ 0) : R.Dist :=
  ⟨L.realize a.val hn, (L.distinguished a.val hn).mpr a.property⟩

theorem residual_injective {a b : R.ResidualIndex} {ha hb}
    (e : L.realizeResidual a ha = L.realizeResidual b hb) : a = b :=
  Subtype.ext (L.realize_injective (congrArg Subtype.val e))

end Sources
end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

/-- A residual index of a proper auxiliary or, in the quasi-split case,
of the given group itself. -/
abbrev FlagIndex :=
  (Σ e, (K e).ResidualIndex) ⊕ {_a : R.ResidualIndex // A.G.toMultipleGroup.IsQuasiSplit}

def indexOrders : H.FlagIndex R K → ℕ × ℕ
  | .inl ⟨e,a⟩ => (K e).indexOrders a.val
  | .inr a => R.indexOrders a.val.val

def indexWeight : H.FlagIndex R K → ℚ
  | .inl ⟨e,_⟩ => (A.C.proper.aux e).weight
  | .inr _ => 1

variable {H R K} {L : H.Sources R K}

namespace Sources

variable (L)

def indexLabel : H.FlagIndex R K → StableLeviLabel.{u,v,w,r} F S
  | .inl ⟨e,a⟩ => (L.aux e).indexLabel a.val
  | .inr a => L.base.indexLabel a.val.val

def realizeFlag (a : H.FlagIndex R K) (hn : (L.indexLabel a).coeff ≠ 0) : H.Flag R K := by
  rcases a with ⟨e,a⟩ | a
  · exact .inl ⟨e,(L.aux e).realizeResidual a hn⟩
  · exact .inr ⟨L.base.realizeResidual a.val hn,a.property⟩

theorem flag_injective {a b : H.FlagIndex R K} {ha hb}
    (h : L.realizeFlag a ha = L.realizeFlag b hb) : a = b := by
  rcases a with ⟨e,a⟩ | a <;> rcases b with ⟨d,b⟩ | b
  · obtain ⟨hed,hab⟩ := Sigma.mk.inj (Sum.inl.inj h)
    subst d
    have eq := (L.aux e).residual_injective (eq_of_heq hab)
    cases eq
    rfl
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext (L.base.residual_injective
      (congrArg Subtype.val (Sum.inr.inj h))))

theorem label_realize (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x)
    (a : H.FlagIndex R K) (hn) :
    L.flagLabel h hk (L.realizeFlag a hn) = L.indexLabel a := by
  rcases a with ⟨e,a⟩ | a
  · exact (L.aux e).label_realize (hk e) a.val hn
  · exact L.base.label_realize h a.val.val hn

theorem orders_realize (a : H.FlagIndex R K) (hn) :
    H.flagOrders R K (L.realizeFlag a hn) = H.indexOrders R K a := by
  rcases a with ⟨e,a⟩ | a
  · exact (L.aux e).orders_realize a.val hn
  · exact L.base.orders_realize a.val.val hn

theorem weight_realize (a : H.FlagIndex R K) (hn) :
    H.groupWeight R K (L.realizeFlag a hn) = H.indexWeight R K a := by
  rcases a with ⟨e,a⟩ | a <;> rfl

end Sources

/-- Match the indices before restricting to the supports of the two
sums. Only one stable coefficient per class is required to be nonzero. -/
structure OrbitSources (X : C.Resolved) (L : H.Sources R K) where
  E : LeviOrbitFamily.{u,max u r}
  product : (Σ b, E.Product b) ↪ R.SourceIndex
  flag : (Σ z, E.Flag z) ↪ H.FlagIndex R K
  nonzero : ∀ b, (L.base.indexLabel (product ⟨b,E.productBase b⟩)).coeff ≠ 0
  products : ∀ b i, StableLeviLabel.Related X (L.base.indexLabel (product ⟨b,i⟩))
    (L.base.indexLabel (product ⟨b,E.productBase b⟩))
  flags : ∀ z j, StableLeviLabel.Related X (L.indexLabel (flag ⟨z,j⟩))
    (L.base.indexLabel (product ⟨z.1,E.productBase z.1⟩))
  prime : ∀ z j, H.indexOrders R K (flag ⟨z,j⟩) = (E.pair z.1 z.2).prime.orders
  original : ∀ b i, R.indexOrders (product ⟨b,i⟩) = (E.inner b).orders
  group : ∀ z j, (H.indexWeight R K (flag ⟨z,j⟩) : ℂ) = (E.pair z.1 z.2).groupCoefficient
  levi : ∀ b g i, R.indexWeight (product ⟨b,i⟩) = (E.pair b g).leviCoefficient

namespace OrbitSources

variable (D : OrbitSources X L) (hrec : CoefficientRecursionStatement.{u,v,w,r})

include hrec in
theorem product_nonzero (x : Σ b, D.E.Product b) :
    (L.base.indexLabel (D.product x)).coeff ≠ 0 :=
  ((D.products x.1 x.2).coeff_eq X hrec).trans_ne (D.nonzero x.1)

include hrec in
theorem flag_nonzero (y : Σ z, D.E.Flag z) :
    (L.indexLabel (D.flag y)).coeff ≠ 0 :=
  ((D.flags y.1 y.2).coeff_eq X hrec).trans_ne (D.nonzero y.1.1)

def terms : (Σ b, D.E.Product b) ↪ R.Q.Term where
  toFun x := L.base.realize (D.product x) (D.product_nonzero hrec x)
  inj' _ _ h := D.product.injective (L.base.realize_injective h)

def lifts : (Σ z, D.E.Flag z) ↪ H.Flag R K where
  toFun y := L.realizeFlag (D.flag y) (D.flag_nonzero hrec y)
  inj' _ _ h := D.flag.injective (L.flag_injective h)

def orbits := D.E.orbits (D.terms hrec) (D.lifts hrec)

theorem weights : D.E.Weights (H := H) (R := R) (K := K) (D.terms hrec) (D.lifts hrec) where
  prime z j := (L.orders_realize _ (D.flag_nonzero hrec ⟨z,j⟩)).trans (D.prime z j)
  original b i := (L.base.orders_realize _ (D.product_nonzero hrec ⟨b,i⟩)).trans (D.original b i)
  group z j := (congrArg (fun a : ℚ => (a : ℂ))
    (L.weight_realize _ (D.flag_nonzero hrec ⟨z,j⟩))).trans (D.group z j)
  levi b g i := (L.base.weight_realize _ (D.product_nonzero hrec ⟨b,i⟩)).trans (D.levi b g i)

def counts (b : D.E.Class) (g : D.E.Over b) :
    FibreCounts (H := H) (R := R) (K := K) (D.orbits hrec) b g :=
  D.E.counts _ _ (D.weights hrec) b g

theorem related_product (h : ∀ x, R.Q.StableSource x) (x : R.Q.Term) (b : D.E.Class)
    (hx : (D.orbits hrec).orbit x = some b) :
    StableLeviLabel.Related X (L.base.label h x) (L.base.label h ((D.orbits hrec).rep b)) := by
  obtain ⟨i,rfl⟩ := (FlagOrbits.index_eq_some (D.terms hrec) (x := x) (b := b)).mp hx
  change StableLeviLabel.Related X (L.base.label h (L.base.realize _ (D.product_nonzero hrec ⟨b,i⟩)))
    (L.base.label h (L.base.realize _ (D.product_nonzero hrec ⟨b,D.E.productBase b⟩)))
  rw [L.base.label_realize, L.base.label_realize]
  exact D.products b i

theorem related_flag (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x)
    (y : H.Flag R K) (z : D.E.Extension) (hy : (D.orbits hrec).flag y = some z) :
    StableLeviLabel.Related X (L.flagLabel h hk y) (L.base.label h ((D.orbits hrec).rep z.1)) := by
  obtain ⟨j,rfl⟩ := (FlagOrbits.index_eq_some (D.lifts hrec) (x := y) (b := z)).mp hy
  change StableLeviLabel.Related X (L.flagLabel h hk (L.realizeFlag _ (D.flag_nonzero hrec ⟨z,j⟩)))
    (L.base.label h (L.base.realize _ (D.product_nonzero hrec ⟨z.1,D.E.productBase z.1⟩)))
  rw [L.label_realize, L.base.label_realize]
  exact D.flags z j

/-- The remaining inputs concern the two sets of places separately. -/
def orbitData {q : FinitePlace F} {T : H.TestLaws R K}
    (added : ∀ b, (D.orbits hrec).LocalExtensions q R.boundedRow (H.flagIntegral R K) b
      (fun g => (D.counts hrec b g).labels))
    (rows : ∀ b i, (R.boundedRow (D.terms hrec ⟨b,i⟩)).Reindex
      (R.boundedRow (D.terms hrec ⟨b,D.E.productBase b⟩)))
    (transfer : ∀ f, Nonempty (CommonTransfers (T.matched f) q (D.orbits hrec))) :
    OrbitData X T L q where
  P := D.orbits hrec
  counts := D.counts hrec
  added := added
  rows := by
    intro x b hx
    let i := (FlagOrbits.indexFibre (D.terms hrec) b).symm ⟨x,hx⟩
    have he : D.terms hrec ⟨b,i⟩ = x :=
      congrArg Subtype.val ((FlagOrbits.indexFibre (D.terms hrec) b).apply_symm_apply ⟨x,hx⟩)
    exact he ▸ rows b i
  original := transfer
  product h x b hx := .inr (D.related_product hrec h x b hx)
  flag h hk y z hy := .inr (D.related_flag hrec h hk y z hy)

end OrbitSources
end IdentityAuxiliaries
end Langlands.Stabilization.Geometric.CoefficientCase
