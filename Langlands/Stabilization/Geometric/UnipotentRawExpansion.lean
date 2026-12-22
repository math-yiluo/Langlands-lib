import Langlands.Stabilization.Geometric.UnipotentReturn
import Langlands.Stabilization.Geometric.UnipotentFlags
import Langlands.Stabilization.Geometric.UnipotentTestReturn

/-! # The two unipotent expansions before central projection

Separate the full term from the proper Levi terms in the coefficient
relation obtained by splitting noninvariant weighted orbital integrals.
-/

noncomputable section

open Langlands.Global Finset
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A} (W : L.WeylOrders)

/-- The ordered set of Levis, ordinary unipotent labels, and weighted orbital
integrals before imposing a central character. The proper Levis below `G`
are enumerated by the indices of the invariant expansion. -/
structure UnipotentRawExpansion where
  Λ : Type u
  [order : PartialOrder Λ]
  [bot : LocallyFiniteOrderBot Λ]
  [intervals : LocallyFiniteOrder Λ]
  G : Λ
  levi : L.Index ≃ ↥(Iio G)
  weight : Λ → ℂ
  nonzero : ∀ M, weight M ≠ 0
  ambient : weight G = W.ambient
  proper : ∀ i, weight (levi i).val = W.levi i
  U : Λ → Type u
  U' : Λ → Type u
  [finite : ∀ M, Fintype (U M)]
  [finite' : ∀ M, Fintype (U' M)]
  Test : Λ → Type u
  a : ∀ M, U M → ℂ
  b : ∀ M, U' M → ℂ
  J : ∀ G M, U M → Test G → ℂ
  J' : ∀ G M, U' M → Test G → ℂ
  unit : ∀ M (_K : Λ), U' M → ℂ
  ind : ∀ M K, U' M → U K → ℂ
  expansions : ∀ G (f : Test G),
    (∑ M ∈ Iic G, weight M / weight G * ∑ x, a M x * J G M x f) =
     ∑ M ∈ Iic G, weight M / weight G * ∑ y, b M y * J' G M y f
  splitting : ∀ G M, M ≤ G → ∀ y (f : Test G),
    J' G M y f = ∑ K ∈ Icc M G, unit M K y * ∑ x, ind M K y x * J G K x f
  independent : ∀ G, LinearIndependent ℂ (J G G)

namespace UnipotentRawExpansion

attribute [instance] order bot intervals finite finite'
attribute [local instance] OrbitalLevis.enumerate

variable {W} (B : UnipotentRawExpansion W)

abbrev sub (i : L.Index) : B.Λ := (B.levi i).val

/-- Apply the noninvariant comparison and use exactly the Weyl ratios of
the fixed-character expansion. -/
theorem relation (hraw : UnipotentReturnStatement.{u,u,u,u}) (x : B.U B.G) :
    B.a B.G x = (∑ y, B.b B.G y * B.unit B.G B.G y * B.ind B.G B.G y x) +
      ∑ᶠ i, W.ratio i * ∑ y, B.b (B.sub i) y * B.unit (B.sub i) B.G y * B.ind (B.sub i) B.G y x := by
  rw [hraw B.weight B.nonzero B.a B.b B.J B.J' B.unit B.ind B.expansions B.splitting
    B.independent B.G x, Iic_eq_cons_Iio, sum_cons, div_self (B.nonzero B.G), one_mul,
    finsum_eq_sum_of_fintype]
  congr 1
  rw [← Finset.sum_attach]
  symm
  apply Fintype.sum_equiv B.levi
  intro i
  rw [B.proper, B.ambient]
  rfl

end UnipotentRawExpansion

namespace CoefficientCase.StableLevel

variable [DecidableEq (Place F)] {S : Finset (Place F)} {p : A.ζ.Part A.V}
    (R : StableLevel A p S)

/-- Orbital lifts of the ordinary labels on both levels. The last two
fields compare individual induced measures on tensor tests. -/
structure TestData where
  B : UnipotentRawExpansion R.W
  P : A.D.UnipotentLifts (B.U B.G)
  Q : R.X.full.SplitLifts (B.U' B.G)
  U : ∀ i, (R.X.sub i).SplitLifts (B.U' (B.sub i))
  original : ∀ f, (A.C.ellipticVector p).val f =
    ∑ x, B.a B.G x * OrbitalLift.value (P.measure x) f
  full : ∀ f, (R.X.full.C.ellipticVector R.Q.full).val f =
    ∑ y, B.b B.G y * OrbitalLift.value (Q.measure y) f
  sub : ∀ i f, ((R.X.sub i).C.ellipticVector (R.Q.sub i)).val f =
    ∑ y, B.b (B.sub i) y * OrbitalLift.value ((U i).measure y) f
  support : ∀ y, A.D.orbital (Q.original y) ∈ A.D.Γunip
  induced : ∀ i y q, q ≠ p →
    (R.L.levi i).indΓ ((R.L.levi i).M.D.orbital ((U i).original y)) q = 0
  tensor : ∀ y f, B.unit B.G B.G y *
      (∑ x, B.ind B.G B.G y x * OrbitalLift.value (P.measure x) f) =
    OrbitalLift.value (Q.measure y) (R.X.full.P.tensor f R.X.unit)
  constantTerm : ∀ i y, ∃ t : (R.X.sub i).P.tests, (R.X.sub i).P.orbital ((U i).added y) t ≠ 0 ∧
    ∀ f g, (R.L.levi i).constantTerm f g →
      (B.unit (B.sub i) B.G y * ∑ x, B.ind (B.sub i) B.G y x * OrbitalLift.value (P.measure x) f) *
          (R.X.sub i).P.orbital ((U i).added y) t =
        R.X.r i ((U i).added y) * OrbitalLift.value ((U i).measure y) ((R.X.sub i).P.tensor g t)

variable {R}

theorem TestData.rows (T : R.TestData)
    (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u})
    (hp : A.ζ.IsUnipotentPart A.V p)
    (he : R.X.full.EllipticInputs ∧ ∀ i, (R.X.sub i).EllipticInputs) :
    ∀ γ ∈ A.D.Γunip, R.X.UnipotentFormulaAt R.W γ :=
  htest R.X R.W p R.Q T.P (T.B.a T.B.G) T.Q (T.B.b T.B.G) (T.B.unit T.B.G T.B.G)
    (T.B.ind T.B.G T.B.G) T.U (fun i => T.B.b (T.B.sub i))
    (fun i => T.B.unit (T.B.sub i) T.B.G) (fun i => T.B.ind (T.B.sub i) T.B.G)
    hp he.1.1 (fun i => (he.2 i).1) T.original T.full T.sub (T.B.relation hraw)
    T.support T.induced T.tensor T.constantTerm

end CoefficientCase.StableLevel
end Langlands.Stabilization.Geometric
