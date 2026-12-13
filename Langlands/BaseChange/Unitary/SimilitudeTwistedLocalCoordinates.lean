import Langlands.BaseChange.Unitary.SimilitudeTwistedClassCoordinates
import Langlands.BaseChange.Unitary.SimilitudeLocalCyclicDescent

/-! # Local twisted conjugacy and the norm quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true


theorem resolutionDescent_place (k K P L : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Field P] [NumberField P] [Field L] [NumberField L] [Algebra k K] [Algebra K P]
    [Algebra k P] [IsScalarTower k K P] [Algebra k L] [FiniteDimensional k K]
    [FiniteDimensional K P] [FiniteDimensional k L] {σ : L ≃ₐ[k] L} {l : ℕ}
    (h : IsCyclicAlgebra σ l) (v : Place k) : ResolutionDescent k K P L (placeCompletion k v) σ l := by
  let : FiniteDimensional k P := Module.Finite.trans K P
  cases v with
  | inl v => exact resolutionDescent_field v.Completion K P h
  | inr v => exact resolutionDescent_field (FiniteCompletion k v) K P h

variable {k M L B K P : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "τ" => unitGaloisAut k L G D.generator
local notation "Y" => normOneSubgroup k H
local notation "E[" R "]" => upperGramPoints D.basis s L R
variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)
  {r : GramReference (R := Adeles k) (K := K) C.centralizer D.generator l}
  {c d : NormQuotient k K P (Adeles k)}

omit [NumberField K] [NumberField P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P] [FiniteDimensional k K] in
theorem twistedGramCoordinate_atPlace (v : Place k) {x : Y}
    (hx : IsTwistedGramCoordinate r (E[Adeles k] x.val) c) :
    IsTwistedGramCoordinate (r.map (adeleProjection k v))
      (E[placeCompletion k v] (atPlace k H v x.val)) (normQuotientMap (adeleProjection k v) c) := by
  have he : E[placeCompletion k v] (atPlace k H v x.val) = _ :=
    upperGramPoints_map D.basis s L (adeleProjection k v) x.val
  rw [he]
  exact IsTwistedGramCoordinate.map (K := K) (P := P) (adeleProjection k v) hx

omit [IsScalarTower k M P] in
theorem twistedConjugate_atPlace_iff (v : Place k) {x y : Y}
    (hx : IsTwistedGramCoordinate r (E[Adeles k] x.val) c)
    (hy : IsTwistedGramCoordinate r (E[Adeles k] y.val) d) :
    IsTwistedConjugate ⊤ ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k v))
      (atPlace k H v x.val) (atPlace k H v y.val) ↔
    normQuotientMap (adeleProjection k v) c = normQuotientMap (adeleProjection k v) d := by
  have hd := resolutionDescent_place k K P L D.cyclic v
  refine Iff.trans ?_ (IsTwistedGramCoordinate.isTwistedConjugate_iff C.involutionNorm D.cyclic hd
    (twistedGramCoordinate_atPlace D C v hx) (twistedGramCoordinate_atPlace D C v hy))
  exact (transportUpperGramTwist (E[placeCompletion k v])
    ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k v))
    ((s).pointsMap (TensorGaloisPoint.coefficientConjugate k L (placeCompletion k v) D.generator))
    (upperGramPoints_twist D.basis s L D.generator) (atPlace k H v x.val) (atPlace k H v y.val)).symm

omit [IsScalarTower k M P] in
theorem sameAwayFromStabilizer_iff {x y : Y}
    (hx : IsTwistedGramCoordinate r (E[Adeles k] x.val) c)
    (hy : IsTwistedGramCoordinate r (E[Adeles k] y.val) d) :
    SimilitudeSameAwayFromStabilizer D x y ↔ ∀ v : Place k, v ≠ .inr D.v₁ →
      normQuotientMap (adeleProjection k v) c = normQuotientMap (adeleProjection k v) d :=
  forall_congr' fun v => forall_congr' fun _ => twistedConjugate_atPlace_iff D C v (x := x) (y := y) hx hy

end Langlands.BaseChange.Unitary
