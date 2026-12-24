import Langlands.Stabilization.Geometric.UnipotentSystemLevels
import Langlands.Stabilization.Geometric.UnipotentSeriesTensor
import Langlands.Stabilization.Geometric.UnipotentDiagonal

/-! # The ordinary expansion in a simultaneous coefficient system -/

noncomputable section

open Langlands.Global Finset
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

/-- Two finite rational series, with the relative normalization of measures. -/
structure UnipotentSeries.Pair (Y : A.Enlargement S) where
  B : Type u
  C : Type u
  [small : Fintype B]
  [large : Fintype C]
  P : UnipotentSeries A.D B
  Q : UnipotentSeries Y.D C
  R : UnipotentSeries.Restriction Y P Q
  z : C → ℂˣ

attribute [instance] UnipotentSeries.Pair.small UnipotentSeries.Pair.large

namespace OrbitalLevis

variable (L : OrbitalLevis A)

/-- Adjoin the ambient group to the indices of the proper Levis. -/
def groupAt : WithTop L.Index → CoefficientCase.{u,v,w,r} F :=
  WithTop.recTopCoe A fun i => (L.levi i).M

variable {L}

def Level.atLevi (Y : L.Level S) : ∀ M, (L.groupAt M).Enlargement S :=
  WithTop.recTopCoe Y.full Y.sub

def Level.testAt (Y : L.Level S) (t : ∀ i, (Y.sub i).P.tests) :
    ∀ M, (Y.atLevi M).P.tests := WithTop.recTopCoe Y.unit t

def WeylOrders.orderAt (W : L.WeylOrders) : WithTop L.Index → ℂ :=
  WithTop.recTopCoe (W.ambient : ℂ) fun i => (W.levi i : ℂ)

omit [DecidableEq (Place F)] in
theorem WeylOrders.orderAt_ne_zero (W : L.WeylOrders) : ∀ M, W.orderAt M ≠ 0 :=
  WithTop.recTopCoe (Nat.cast_ne_zero.mpr W.ambient_pos.ne')
    (fun i => Nat.cast_ne_zero.mpr (W.levi_pos i).ne')

attribute [local instance] OrbitalLevis.enumerate

variable [PartialOrder L.Index]

local instance leviIntervals : LocallyFiniteOrder (WithTop L.Index) := Fintype.toLocallyFiniteOrder

local instance leviInitials : LocallyFiniteOrderBot (WithTop L.Index) where
  finsetIio a := univ.filter (· < a)
  finsetIic a := univ.filter (· ≤ a)
  finset_mem_Iic _ _ := by simp
  finset_mem_Iio _ _ := by simp

/-- Enumerate the strict initial interval, also when the group has no proper Levis. -/
def properInterval (L : OrbitalLevis A) [PartialOrder L.Index] :
    L.Index ≃ ↥(Iio (⊤ : WithTop L.Index)) where
  toFun i := ⟨i, mem_Iio.mpr (WithTop.coe_lt_top _)⟩
  invFun i := i.val.untop (mem_Iio.mp i.property).ne
  left_inv i := WithTop.untop_coe i
  right_inv _ := Subtype.ext (WithTop.coe_untop _ _)

/-- Ordinary expansions and splitting on the interval of Levis. The diagonal
rows use the restriction of rational labels. Induction to the ambient group
factors through ordinary induction at the original places. -/
structure OrdinaryIntegrals (W : L.WeylOrders) (Y : L.Level S) where
  series : ∀ M, UnipotentSeries.Pair (Y.atLevi M)
  t : ∀ i, (Y.sub i).P.tests
  nonzero : ∀ i y, (Y.sub i).P.orbital ((series ↑i).R.added y) (t i) ≠ 0
  Test : WithTop L.Index → Type u
  J : ∀ H M, (series M).B → Test H → ℂ
  J' : ∀ H M, (series M).C → Test H → ℂ
  unit : ∀ M (_K : WithTop L.Index), (series M).C → ℂ
  ind : ∀ M K, (series M).C → (series K).B → ℂ
  diagonal : ∀ M, unit M M = (series M).R.unit (series M).z (Y.testAt t M)
  weighted : ∀ i : L.Index, unit ↑i ⊤ = (series ↑i).R.weighted (series ↑i).z (Y.r i)
  restrict : ∀ M, ind M M = (series M).R.ind (series M).z
  induce : ∀ i : L.Index, (series ↑i).B → (series ⊤).B → ℂ
  transitive : ∀ (i : L.Index) y x, ind ↑i ⊤ y x = ∑ b, ind ↑i ↑i y b * induce i b x
  term : ∀ i f g, (L.levi i).constantTerm f g → ∀ b,
    (∑ x, induce i b x * OrbitalLift.value ((series ⊤).P.P.measure x) f) =
      OrbitalLift.value ((series ↑i).P.P.measure b) g
  lift : ∀ M (f : (L.groupAt M).T.space), ∃ d,
    ∀ x, J M M x d = OrbitalLift.value ((series M).P.P.measure x) f
  expansions : ∀ H (d : Test H),
    (∑ M ∈ Iic H, W.orderAt M / W.orderAt H * ∑ x, (series M).P.a x * J H M x d) =
     ∑ M ∈ Iic H, W.orderAt M / W.orderAt H * ∑ y, (series M).Q.a y * J' H M y d
  splitting : ∀ H M, M ≤ H → ∀ y d, J' H M y d =
    ∑ K ∈ Icc M H, unit M K y * ∑ x, ind M K y x * J H K x d

namespace OrdinaryIntegrals

variable {W : L.WeylOrders} {Y : L.Level S} (D : OrdinaryIntegrals W Y)

/-- The two series on the actual cases give finite indexing and coefficients.
Independence follows from simultaneous matching at the smaller level. -/
def raw (hi : UnipotentInterpolationStatement.{u,u,u}) : UnipotentRawExpansion W where
  Λ := WithTop L.Index
  G := ⊤
  levi := L.properInterval
  weight := W.orderAt
  nonzero := W.orderAt_ne_zero
  ambient := rfl
  proper _ := rfl
  U M := (D.series M).B
  U' M := (D.series M).C
  Test := D.Test
  a M := (D.series M).P.a
  b M := (D.series M).Q.a
  J := D.J
  J' := D.J'
  unit := D.unit
  ind := D.ind
  expansions := D.expansions
  splitting := D.splitting
  independent M := (D.series M).P.independent hi _ (D.lift M)

def indexing (hi : UnipotentInterpolationStatement.{u,u,u}) : (D.raw hi).RationalIndexing where
  ambient := (D.series ⊤).P.labels
  proper i := (D.series ↑i).P.labels

/-- At each Levi the same ordinary test realizes both diagonals. -/
theorem both (M : WithTop L.Index) (f : (L.groupAt M).T.space) :
    ∃ d, (∀ x, D.J M M x d = OrbitalLift.value ((D.series M).P.P.measure x) f) ∧
      ∀ y, D.J' M M y d = OrbitalLift.value ((D.series M).Q.P.measure y)
        ((Y.atLevi M).P.tensor f (Y.testAt D.t M)) := by
  obtain ⟨d, hd⟩ := D.lift M f
  refine ⟨d, hd, fun y => ?_⟩
  rw [D.splitting M M le_rfl, Icc_self, sum_singleton, D.diagonal, D.restrict]
  simp only [hd]
  exact (D.series M).R.tensor _ _ _ _

/-- Transitivity of induction and the ordinary constant term tie the two
induced rows to the same test on the ambient group. -/
theorem induced (i : L.Index) (f : A.T.space) (g : (L.levi i).M.T.space)
    (hg : (L.levi i).constantTerm f g) (d : D.Test ⊤) (e : D.Test ↑i)
    (hd : ∀ x, D.J ⊤ ⊤ x d = OrbitalLift.value ((D.series ⊤).P.P.measure x) f)
    (he : ∀ b, D.J ↑i ↑i b e = OrbitalLift.value ((D.series ↑i).P.P.measure b) g)
    (y : (D.series ↑i).C) :
    (∑ x, D.ind ↑i ⊤ y x * D.J ⊤ ⊤ x d) = ∑ b, D.ind ↑i ↑i y b * D.J ↑i ↑i b e := by
  simp only [D.transitive, hd, he, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, D.term i f g hg b]

end OrdinaryIntegrals
end OrbitalLevis

namespace CoefficientSystem.Resolved

open CoefficientCase

variable {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    {L : X.LeviData A} [PartialOrder L.L.Index] {Y : L.L.Level S}

/-- Form the enlargement at every identity part using the same ordinary
expansion. Projection at the original places is used only for the ambient
group, and at the new places for all Levis including the ambient group. -/
def enlargementOfIntegrals (ha : A ∈ X.cases)
    (full : X.ProductBasis Y.full) (sub : ∀ i, X.ProductBasis (Y.sub i))
    (s : ∀ i, (Y.sub i).I.Stable → ℂ) (D : OrbitalLevis.OrdinaryIntegrals L.W Y)
    (original : (D.series ⊤).P.FromInvariant A.C)
    (enlarged : ∀ M, (D.series M).Q.FromInvariant (Y.atLevi M).C)
    (hl : UnipotentLabelEquivalenceStatement.{u}) (hu : UnipotentClassStatement.{u})
    (hc : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hp : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hi : UnipotentInterpolationStatement.{u,u,u})
    (hd : UnipotentDiagonalStatement.{u,v,w,r}) : EnlargementData L S where
  Y := Y
  s := s
  full := full
  sub := sub
  expansion p hpart Q := by
    let R : StableLevel A p S := ⟨L.L, L.W, Y, Q, s⟩
    have h₀ := (D.series ⊤).P.projectsAt original (X.elliptic ha) hl hu hc hp
    have h₁ := (D.series ⊤).Q.projectsAt (enlarged ⊤) full.elliptic.1 hl hu hc hp
    have h₂ (i : L.L.Index) := (D.series ↑i).Q.projectsAt (enlarged ↑i)
      (sub i).elliptic.1 hl hu hc hp
    have hw (i : L.L.Index) y c k
        (he : ((D.series ↑i).Q.P.rep y).orbitalClass = (Y.sub i).P.productClass c k) :
        (Y.sub i).P.orbital k (D.t i) ≠ 0 ∧
          D.unit ↑i ⊤ y * (Y.sub i).P.orbital k (D.t i) =
            Y.r i k * D.unit ↑i ↑i y := by
      rw [D.weighted i, D.diagonal]
      exact (D.series ↑i).R.compatible (D.series ↑i).z (D.t i) (Y.r i) (D.nonzero i) y c k he
    have htest := hd R (D.raw hi) (D.series ⊤).P.P (D.series ⊤).Q.P
      (fun i => (D.series ↑i).Q.P) D.t hpart full.elliptic (fun i => (sub i).elliptic)
      L.support h₀ h₁ h₂ hw
    have hT : ∃ T : R.TestData, T.B = D.raw hi := by
      apply htest
      intro f
      obtain ⟨d, hd₀, hd₁⟩ := D.both ⊤ f
      refine ⟨d, hd₀, hd₁, fun i => ?_⟩
      obtain ⟨g, hg⟩ := (L.L.levi i).exists_term f
      obtain ⟨e, he₀, he₁⟩ := D.both ↑i g
      exact ⟨g, e, hg, he₁, D.induced i f g hg d e hd₀ he₀⟩
    obtain ⟨T, hT⟩ := hT
    refine ⟨T, ?_⟩
    change Nonempty T.B.RationalIndexing
    rw [hT]
    exact ⟨D.indexing hi⟩

end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
