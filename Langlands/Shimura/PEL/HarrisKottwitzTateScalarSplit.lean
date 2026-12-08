import Langlands.Shimura.PEL.HarrisKottwitzAdelicScalarSplit
import Langlands.AbelianScheme.Tate.WeilPrimeAwaySplit

/-! # The finite-adelic actions under the Tate and twist splittings -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Langlands.AbelianScheme Langlands.Shimura.PEL

variable (p : ℕ) [Fact p.Prime]

section Scalars

variable {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

/-- The Tate splitting intertwines the action of an adele with the actions
of its two coefficients. -/
theorem rationalTatePrimeAwayEquiv_finiteAdeleAction {S : Scheme.{u}}
    (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S)
    (a : FiniteAdeles ℚ) (x : GroupScheme.Tate.RationalFull G T) :
    GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv G T p
        (GroupScheme.Tate.finiteAdeleAction G T (fun _ => True) h a x) =
      ((finiteAdelesPrimeAwayEquiv p a).1 •
          (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv G T p x).1,
        GroupScheme.Tate.primeToFiniteAdeleAction G T hAway (finiteAdelesPrimeAwayEquiv p a).2
          (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv G T p x).2) := by
  let r := (RationalProfiniteIntegerAdeleComparison.rationalEquiv h).symm a
  have hr : (finiteAdelesPrimeAwayEquiv p a).1 = ProfiniteIntegerRing.rationalToPadic p r := by
    simpa only [r, AlgEquiv.apply_symm_apply] using rationalEquiv_primeProjection p h r
  apply Prod.ext
  · exact (congrArg Prod.fst
      (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_scalarAction G T p r x)).trans
      (congrArg (· • (GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv G T p x).1) hr.symm)
  · exact GroupScheme.Tate.rationalRestrictAway_finiteAdeleAction G T hAway a x

/-- The twist splitting intertwines the finite-adelic scalar action. -/
theorem rationalTwistPrimeAwayEquiv_finiteAdeleAction
    (R : Type u) [CommRing R] (a : FiniteAdeles ℚ) (x : TateTwist.Divisibility.RationalFull R) :
    TateTwist.Divisibility.rationalPrimeAwayEquiv R p
        (TateTwist.Divisibility.finiteAdeleAction R (fun _ => True) h a x) =
      ((finiteAdelesPrimeAwayEquiv p a).1 •
          (TateTwist.Divisibility.rationalPrimeAwayEquiv R p x).1,
        TateTwist.Divisibility.primeToFiniteAdeleAction R hAway (finiteAdelesPrimeAwayEquiv p a).2
          (TateTwist.Divisibility.rationalPrimeAwayEquiv R p x).2) := by
  let r := (RationalProfiniteIntegerAdeleComparison.rationalEquiv h).symm a
  have hr : (finiteAdelesPrimeAwayEquiv p a).1 = ProfiniteIntegerRing.rationalToPadic p r := by
    simpa only [r, AlgEquiv.apply_symm_apply] using rationalEquiv_primeProjection p h r
  apply Prod.ext
  · exact (congrArg Prod.fst
      (TateTwist.Divisibility.rationalPrimeAwayEquiv_scalarAction R p r x)).trans
      (congrArg (· • (TateTwist.Divisibility.rationalPrimeAwayEquiv R p x).1) hr.symm)
  · exact TateTwist.Divisibility.rationalRestrictAway_finiteAdeleAction R hAway a x

end Scalars

variable (B : Type v) [Ring B] [Algebra ℚ B]

/-- Project the coefficient in the tensor algebra to the prime field. -/
abbrev primeTensorProjection :
    (B ⊗[ℚ] FiniteAdeles ℚ) →ₐ[ℚ] (B ⊗[ℚ] ℚ_[p]) :=
  Algebra.TensorProduct.map (AlgHom.id ℚ B)
    ((AlgHom.fst ℚ ℚ_[p] (PrimeToFiniteAdeles p)).comp (finiteAdelesPrimeAwayEquiv p).toAlgHom)

/-- Restrict the coefficient in the tensor algebra away from the prime. -/
abbrev awayTensorProjection :
    (B ⊗[ℚ] FiniteAdeles ℚ) →ₐ[ℚ] (B ⊗[ℚ] PrimeToFiniteAdeles p) :=
  Algebra.TensorProduct.map (AlgHom.id ℚ B)
    ((AlgHom.snd ℚ ℚ_[p] (PrimeToFiniteAdeles p)).comp (finiteAdelesPrimeAwayEquiv p).toAlgHom)

section Source

variable (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]

/-- The tensor algebra acts on each factor of the split reference space
through its corresponding coefficient projection. -/
theorem adelicTensorPrimeAwayEquiv_algebraAction
    (b : B ⊗[ℚ] FiniteAdeles ℚ) (x : FiniteAdeles ℚ ⊗[ℚ] V) :
    adelicTensorPrimeAwayEquiv p V (scalarExtensionAlgebraAction B V (FiniteAdeles ℚ) b x) =
      (scalarExtensionAlgebraAction B V ℚ_[p] (primeTensorProjection p B b)
          (adelicTensorPrimeAwayEquiv p V x).1,
        scalarExtensionAlgebraAction B V (PrimeToFiniteAdeles p) (awayTensorProjection p B b)
          (adelicTensorPrimeAwayEquiv p V x).2) := by
  induction b using TensorProduct.inductionOn with
  | tmul d a =>
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      simp only [scalarExtensionAlgebraAction_tmul, adelicTensorPrimeAwayEquiv_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.comp_apply,
        AlgHom.fst_apply, AlgHom.snd_apply, AlgEquiv.coe_toAlgHom, map_mul]
      rfl
    | add x y hx hy =>
      simp only [map_add, Prod.fst_add, Prod.snd_add] at *
      rw [hx, hy]
      rfl
  | add b c hb hc =>
    simp only [map_add, LinearMap.add_apply] at *
    rw [hb, hc]
    rfl

end Source

section Tate

variable {S : Scheme.{u}} (A : AbelianScheme S) (T : Over S)
  (i : B →ₐ[ℚ] Rationalization.End A)

/-- The tensor-algebra action on the prime-adic Tate space extends the
rational endomorphism action and the intrinsic prime-adic scalar action. -/
def primeTateAlgebraAction :
    (B ⊗[ℚ] ℚ_[p]) →ₐ[ℚ] Module.End ℚ_[p] (Tate.PrimeAdic.Rational A T p) :=
  Algebra.TensorProduct.lift ((Tate.PrimeAdic.rationalEndAction T p A).comp i)
    ((Algebra.ofId ℚ_[p] (Module.End ℚ_[p] (Tate.PrimeAdic.Rational A T p))).restrictScalars ℚ)
    (fun d c => (Algebra.commutes c (Tate.PrimeAdic.rationalEndAction T p A (i d))).symm)

/-- The prime-adic Tate module with its tensor-algebra action. -/
@[instance_reducible]
def primeTateAlgebraModule : Module (B ⊗[ℚ] ℚ_[p]) (Tate.PrimeAdic.Rational A T p) :=
  Module.compHom _ (primeTateAlgebraAction p B A T i).toRingHom

@[simp] theorem primeTateAlgebraAction_tmul (d : B) (a : ℚ_[p]) (x : Tate.PrimeAdic.Rational A T p) :
    primeTateAlgebraAction p B A T i (d ⊗ₜ[ℚ] a) x =
      Tate.PrimeAdic.rationalHomMap T p (i d).asHom (a • x) := rfl

variable {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "splitTate" =>
  GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p

/-- The finite-adelic Tate action splits into the actions of the projected
tensor algebras. -/
theorem rationalTatePrimeAwayEquiv_algebraAction
    (b : B ⊗[ℚ] FiniteAdeles ℚ) (x : Tate.RationalFull A T) :
    splitTate (Tate.finiteAdeleAlgebraAction A T (fun _ => True) h i b x) =
      (primeTateAlgebraAction p B A T i (primeTensorProjection p B b) (splitTate x).1,
        Tate.primeToFiniteAdeleAlgebraAction A T hAway i (awayTensorProjection p B b)
          (splitTate x).2) := by
  induction b using TensorProduct.inductionOn with
  | tmul d a =>
    simp only [Tate.finiteAdeleAlgebraAction_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply,
      AlgEquiv.coe_toAlgHom, primeTateAlgebraAction_tmul, Tate.primeToFiniteAdeleAlgebraAction_tmul]
    have hs := rationalTatePrimeAwayEquiv_finiteAdeleAction p hAway A.toGrp T a x
    apply Prod.ext
    · change (splitTate (Tate.rationalHomMap T (fun _ => True) (i d).asHom
          (Tate.finiteAdeleAction A T (fun _ => True) h a x))).1 = _
      rw [GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_fst,
        Tate.PrimeComparison.rationalFullToPrime_homMap]
      exact congrArg (Tate.PrimeAdic.rationalHomMap T p (i d).asHom) (congrArg Prod.fst hs)
    · change (splitTate (Tate.rationalHomMap T (fun _ => True) (i d).asHom
          (Tate.finiteAdeleAction A T (fun _ => True) h a x))).2 = _
      rw [GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv_snd,
        Tate.rationalRestrictAway_homMap]
      exact congrArg (Tate.rationalHomMap T (fun n => n.Coprime p) (i d).asHom)
        (congrArg Prod.snd hs)
  | add b c hb hc =>
    simp only [map_add, LinearMap.add_apply] at *
    rw [hb, hc]
    rfl

end Tate

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
