import Langlands.Shimura.PEL.HarrisAwayFrameTuple
import Langlands.Shimura.PEL.HarrisAwayFrameScale
import Langlands.Shimura.PEL.HarrisAwayFrameIntegralOrbit
import Langlands.Shimura.PEL.PrimeWeilFrameLift
import Langlands.AbelianScheme.Tate.PrimeComparisonProof

/-! # `ℓ`-adic frames obtained from away frames -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v w

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.GroupScheme.Tate.AwayPlace

open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.GroupScheme.Tate.PrimeComparison

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S) (p : ℕ)

/-- A rational away Tate vector is the image of an integral away Tate vector exactly when all
its `ℓ`-adic coordinates are integral. -/
theorem mem_range_toRational_iff (z : RationalAway G T p) :
    (∃ x : Away G T p, toRational G T (fun n => Nat.Coprime n p) x = z) ↔
      ∀ v : PrimeToFinitePlace p,
        tateEval G T p v z ∈ PrimeAdic.integralImage G T (placePrime p v) := by
  constructor
  · rintro ⟨x, rfl⟩ v
    refine ⟨awayToPrime G T (placePrime p v) p (coprime_placePrime p v) x, ?_⟩
    exact (rationalToPrime_toRational G T _ _ _ x).symm
  · intro hz
    have hz' : ∀ v : PrimeToFinitePlace p, ∃ y : PrimeAdic.Integral G T (placePrime p v),
        PrimeAdic.toRational G T (placePrime p v) y = tateEval G T p v z := fun v =>
      (PrimeAdic.mem_integralImage G T (placePrime p v) _).mp (hz v)
    choose y hy using hz'
    obtain ⟨e, he, -, -⟩ := awayPrimeProductComparison G T p
    obtain ⟨x, hx⟩ := e.surjective
      (Equiv.piCongrLeft (fun q : TateTwist.Divisibility.AwayPrime p =>
        PrimeAdic.Integral G T (q.val : ℕ)) (placeAwayPrimeEquiv p) y)
    refine ⟨x, ext_tateEval G T p fun v => ?_⟩
    have hxv : awayToPrime G T (placePrime p v) p (coprime_placePrime p v) x = y v := by
      have h1 := congrFun hx (placeAwayPrimeEquiv p v)
      have h2 : e x (placeAwayPrimeEquiv p v) = toAwayPrimeProduct G T p x
          (placeAwayPrimeEquiv p v) := by
        rw [← he]
        rfl
      rw [h2, Equiv.piCongrLeft_apply_apply] at h1
      exact h1
    change rationalToPrime G T _ _ _ (toRational G T _ x) = _
    rw [rationalToPrime_toRational]
    change PrimeAdic.toRational G T (placePrime p v)
      (awayToPrime G T (placePrime p v) p (coprime_placePrime p v) x) = _
    rw [hxv, hy]

/-- The integral part of the rational away Tate module read off from the `ℓ`-adic coordinates
is the image of the integral away Tate module. -/
theorem mem_awayIntegralImage_iff_exists (z : RationalAway G T p) :
    z ∈ awayIntegralImage G T p ↔
      ∃ x : Away G T p, toRational G T (fun n => Nat.Coprime n p) x = z := by
  rw [mem_awayIntegralImage, mem_range_toRational_iff]

end Langlands.GroupScheme.Tate.AwayPlace

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

variable (p : ℕ) {V : Type*} [AddCommGroup V] [Module ℚ V] {κ : Type*} [Fintype κ]
  (b : Module.Basis κ ℚ V)

/-- The prime-to-`p` finite-adelic tensor whose `ℓ`-adic coordinate at one retained place is
prescribed and whose coordinates at all other retained places vanish. -/
def ofPadicSingle (v : PrimeToFinitePlace p) (x : ℚ_[placePrime p v] ⊗[ℚ] V) :
    PrimeToFiniteAdeles p ⊗[ℚ] V := by
  classical
  exact ofPadic p b (Pi.single v x) (eventually_cofinite.mpr ((Set.finite_singleton v).subset
    fun w hw => by
      by_contra hne
      exact hw (by rw [Pi.single_eq_of_ne hne]; exact zero_mem _)))

@[simp] theorem padicEvalTensor_ofPadicSingle_self (v : PrimeToFinitePlace p)
    (x : ℚ_[placePrime p v] ⊗[ℚ] V) : padicEvalTensor p v (ofPadicSingle p b v x) = x := by
  classical
  unfold ofPadicSingle
  rw [padicEvalTensor_ofPadic]
  convert Pi.single_eq_same (M := fun w : PrimeToFinitePlace p => ℚ_[placePrime p w] ⊗[ℚ] V) v x

theorem padicEvalTensor_ofPadicSingle_of_ne {v w : PrimeToFinitePlace p} (hwv : w ≠ v)
    (x : ℚ_[placePrime p v] ⊗[ℚ] V) : padicEvalTensor p w (ofPadicSingle p b v x) = 0 := by
  classical
  unfold ofPadicSingle
  rw [padicEvalTensor_ofPadic]
  convert Pi.single_eq_of_ne (M := fun w : PrimeToFinitePlace p => ℚ_[placePrime p w] ⊗[ℚ] V)
    hwv x

/-- The prime-to-`p` finite adele that is `1` at every retained place except one, where it
is `0`. -/
def awayIdempotentCompl (v : PrimeToFinitePlace p) : PrimeToFiniteAdeles p := by
  classical
  exact ofPadicScalar p (fun w => if w = v then 0 else 1)
    (Eventually.of_forall fun w => by split_ifs <;> simp)

theorem padicEval_awayIdempotentCompl_self (v : PrimeToFinitePlace p) :
    padicEval p v (awayIdempotentCompl p v) = 0 := by
  classical
  unfold awayIdempotentCompl
  rw [padicEval_ofPadicScalar]
  simp

theorem padicEval_awayIdempotentCompl_of_ne {v w : PrimeToFinitePlace p} (hwv : w ≠ v) :
    padicEval p w (awayIdempotentCompl p v) = 1 := by
  classical
  unfold awayIdempotentCompl
  rw [padicEval_ofPadicScalar]
  simp [hwv]

/-- The prime-to-`p` finite adele that is `1` at one retained place and `0` at all others. -/
def awayIdempotent (v : PrimeToFinitePlace p) : PrimeToFiniteAdeles p := by
  classical
  exact ofPadicScalar p (fun w => if w = v then 1 else 0)
    (Eventually.of_forall fun w => by split_ifs <;> simp)

theorem padicEval_awayIdempotent_self (v : PrimeToFinitePlace p) :
    padicEval p v (awayIdempotent p v) = 1 := by
  classical
  unfold awayIdempotent
  rw [padicEval_ofPadicScalar]
  simp

theorem padicEval_awayIdempotent_of_ne {v w : PrimeToFinitePlace p} (hwv : w ≠ v) :
    padicEval p w (awayIdempotent p v) = 0 := by
  classical
  unfold awayIdempotent
  rw [padicEval_ofPadicScalar]
  simp [hwv]

end Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Global.PrimeToFiniteAdeleCoordinates Langlands.AbelianScheme Langlands.Shimura.PEL

section Restriction

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable {p : ℕ} {preservation : pullbackTensorComparisonIsIsoStatement.{u}}
  {composition : PullbackTensorCompositionStatement.{u}}
  {unitCoherence : PullbackTensorUnitCoherenceStatement.{u}}
  {associativity : ExplicitPullbackTensorAssociativityStatement.{u}}
  {comparison : TensorMonoidalLeftUnitorComparisonStatement.{u}}
  {symmetry : PullbackTensorSymmetryStatement.{u}}
  {stability : PicardZeroPullbackStatement.{u}}
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  {hA : HasDualScheme A} {geometryA : DualSchemeGeometry A hA}
  {MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {compatibility : RelativeFiniteWeilTransitionStatement.{u}} {T : Over S}
  {lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry)}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {B : Type v} [Ring B] [Algebra ℚ B] {i : B →ₐ[ℚ] Rationalization.End A}
  {V : Type w} [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  {ψ : LinearMap.BilinForm ℚ V} {κ : Type*} [Fintype κ]

local notation "AwayFrame" => AwayWeilHom0Frame p hAway preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam
  B i V ψ
local notation "tateEval" => GroupScheme.Tate.AwayPlace.tateEval A.toGrp T p
local notation "Ql[" v "]" => ℚ_[(placePrime p v : ℕ)]

/-- The `ℓ`-adic map at a retained place `v` of an away frame: evaluate the frame on the
finite-adelic tensor with the given coordinate at `v` and zero coordinates elsewhere, and take
the `ℓ`-adic Tate coordinate at `v`. -/
def primeMapOfAway (ξ : AwayFrame) (b : Module.Basis κ ℚ V) (v : PrimeToFinitePlace p)
    (x : Ql[v] ⊗[ℚ] V) : GroupScheme.Tate.PrimeAdic.Rational A.toGrp T (placePrime p v : ℕ) :=
  tateEval v (ξ.1 (ofPadicSingle p b v x))

/-- The `ℓ`-adic coordinate at `v` of the value of an away frame depends only on the `ℓ`-adic
coordinate of the source tensor at `v`. -/
theorem tateEval_awayFrame_eq (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (v : PrimeToFinitePlace p) (y : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    tateEval v (ξ.1 y) = primeMapOfAway ξ b v (padicEvalTensor p v y) := by
  let _ := scalarExtensionAlgebraModule B V (PrimeToFiniteAdeles p)
  let _ := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  set y' := y - ofPadicSingle p b v (padicEvalTensor p v y) with hy'
  have hy0 : padicEvalTensor p v y' = 0 := by
    rw [hy', map_sub, padicEvalTensor_ofPadicSingle_self, sub_self]
  let c : B ⊗[ℚ] PrimeToFiniteAdeles p := (1 : B) ⊗ₜ[ℚ] awayIdempotentCompl p v
  have hc : scalarExtensionAlgebraAction B V (PrimeToFiniteAdeles p) c y' = y' := by
    refine ext_padicEvalTensor p b fun w => ?_
    rw [padicEvalTensor_scalarExtensionAlgebraAction, tensorPadicEval_tmul]
    by_cases hwv : w = v
    · subst hwv
      rw [hy0, map_zero]
    · rw [padicEval_awayIdempotentCompl_of_ne p hwv, ← Algebra.TensorProduct.one_def, map_one,
        Module.End.one_apply]
  have hzero : tateEval v (ξ.1 y') = 0 := by
    rw [← hc]
    have hs := ξ.1.map_smul c y'
    change ξ.1 (scalarExtensionAlgebraAction B V (PrimeToFiniteAdeles p) c y') =
      Tate.primeToFiniteAdeleAlgebraAction A T hAway i c (ξ.1 y') at hs
    rw [hs, tateEval_primeToFiniteAdeleAlgebraAction p A T B i hAway hp, tensorPadicEval_tmul,
      padicEval_awayIdempotentCompl_self, TensorProduct.tmul_zero, map_zero,
      LinearMap.zero_apply]
  have hsplit : y = ofPadicSingle p b v (padicEvalTensor p v y) + y' := by
    rw [hy', add_sub_cancel]
  calc tateEval v (ξ.1 y) = tateEval v (ξ.1 (ofPadicSingle p b v (padicEvalTensor p v y))) +
        tateEval v (ξ.1 y') := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_add]
    _ = primeMapOfAway ξ b v (padicEvalTensor p v y) := by
        rw [hzero, add_zero]
        rfl

theorem primeMapOfAway_add (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (v : PrimeToFinitePlace p) (x x' : Ql[v] ⊗[ℚ] V) :
    primeMapOfAway ξ b v (x + x') = primeMapOfAway ξ b v x + primeMapOfAway ξ b v x' := by
  have h := tateEval_awayFrame_eq hp ξ b v (ofPadicSingle p b v x + ofPadicSingle p b v x')
  have e : padicEvalTensor p v (ofPadicSingle p b v x + ofPadicSingle p b v x') = x + x' := by
    rw [map_add (padicEvalTensor p v), padicEvalTensor_ofPadicSingle_self,
      padicEvalTensor_ofPadicSingle_self]
  rw [e, map_add, map_add] at h
  exact h.symm

theorem primeMapOfAway_zero (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (v : PrimeToFinitePlace p) : primeMapOfAway ξ b v 0 = 0 := by
  have h := tateEval_awayFrame_eq hp ξ b v 0
  rw [map_zero, map_zero, map_zero] at h
  exact h.symm

/-- An away frame takes the finite-adelic tensor with a single nonzero coordinate at `v` to the
rational away Tate vector with the same single nonzero coordinate. -/
theorem awayFrame_ofPadicSingle (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (v : PrimeToFinitePlace p) (x : Ql[v] ⊗[ℚ] V) (w : PrimeToFinitePlace p) (hwv : w ≠ v) :
    tateEval w (ξ.1 (ofPadicSingle p b v x)) = 0 := by
  rw [tateEval_awayFrame_eq hp ξ b w, padicEvalTensor_ofPadicSingle_of_ne p b hwv,
    primeMapOfAway_zero hp]

/-- The `ℓ`-adic map at `v` of an away frame is a tensor-linear isomorphism. -/
def primeEquivOfAway (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (v : PrimeToFinitePlace p) :
    letI := scalarExtensionAlgebraModule B V Ql[v]
    letI := primeTateAlgebraModule (placePrime p v : ℕ) B A T i
    (Ql[v] ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] Ql[v]] Tate.PrimeAdic.Rational A T (placePrime p v : ℕ) := by
  classical
  letI := scalarExtensionAlgebraModule B V Ql[v]
  letI := primeTateAlgebraModule (placePrime p v : ℕ) B A T i
  letI := scalarExtensionAlgebraModule B V (PrimeToFiniteAdeles p)
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  let single : Tate.PrimeAdic.Rational A T (placePrime p v : ℕ) → Tate.RationalAway A T p :=
    fun z => GroupScheme.Tate.AwayPlace.ofTate A.toGrp T p
      (Pi.single (M := fun w : PrimeToFinitePlace p =>
        GroupScheme.Tate.PrimeAdic.Rational A.toGrp T (placePrime p w : ℕ)) v z)
      (eventually_cofinite.mpr ((Set.finite_singleton v).subset fun w hw => by
        by_contra hne
        exact hw (by rw [Pi.single_eq_of_ne hne]; exact zero_mem _)))
  have hsingle : ∀ z, tateEval v (single z) = z := fun z => by
    simp only [single, GroupScheme.Tate.AwayPlace.tateEval_ofTate, Pi.single_eq_same]
  exact
    { toFun := primeMapOfAway ξ b v
      invFun := fun z => padicEvalTensor p v (ξ.1.symm (single z))
      map_add' := primeMapOfAway_add hp ξ b v
      map_smul' := by
        intro c x
        change primeMapOfAway ξ b v (scalarExtensionAlgebraAction B V Ql[v] c x) =
          primeTateAlgebraAction (placePrime p v : ℕ) B A T i c (primeMapOfAway ξ b v x)
        induction c using TensorProduct.inductionOn with
        | tmul d r =>
          let r' : PrimeToFiniteAdeles p := ofPadicScalar p
            (Pi.single (M := fun w : PrimeToFinitePlace p => ℚ_[(placePrime p w : ℕ)]) v r)
            (eventually_cofinite.mpr ((Set.finite_singleton v).subset fun w hw => by
              by_contra hne
              exact hw (by rw [Pi.single_eq_of_ne hne]; simp)))
          have hr' : padicEval p v r' = r := by
            simp only [r', padicEval_ofPadicScalar, Pi.single_eq_same]
          have key := tateEval_awayFrame_eq hp ξ b v
            (scalarExtensionAlgebraAction B V (PrimeToFiniteAdeles p) (d ⊗ₜ[ℚ] r')
              (ofPadicSingle p b v x))
          rw [padicEvalTensor_scalarExtensionAlgebraAction, tensorPadicEval_tmul, hr',
            padicEvalTensor_ofPadicSingle_self] at key
          rw [← key]
          have hs := ξ.1.map_smul (d ⊗ₜ[ℚ] r') (ofPadicSingle p b v x)
          change ξ.1 (scalarExtensionAlgebraAction B V (PrimeToFiniteAdeles p) (d ⊗ₜ[ℚ] r')
              (ofPadicSingle p b v x)) = Tate.primeToFiniteAdeleAlgebraAction A T hAway i
              (d ⊗ₜ[ℚ] r') (ξ.1 (ofPadicSingle p b v x)) at hs
          rw [hs, tateEval_primeToFiniteAdeleAlgebraAction p A T B i hAway hp,
            tensorPadicEval_tmul, hr']
          rfl
        | add c c' hc hc' =>
          rw [map_add, LinearMap.add_apply, primeMapOfAway_add hp, hc, hc', map_add,
            LinearMap.add_apply]
      left_inv := fun x => by
        have heq : single (primeMapOfAway ξ b v x) = ξ.1 (ofPadicSingle p b v x) := by
          refine GroupScheme.Tate.AwayPlace.ext_tateEval A.toGrp T p fun w => ?_
          by_cases hwv : w = v
          · subst hwv
            rw [hsingle]
            rfl
          · rw [awayFrame_ofPadicSingle hp ξ b v x w hwv]
            simp only [single, GroupScheme.Tate.AwayPlace.tateEval_ofTate,
              Pi.single_eq_of_ne hwv]
        change padicEvalTensor p v (ξ.1.symm (single (primeMapOfAway ξ b v x))) = x
        rw [heq, LinearEquiv.symm_apply_apply, padicEvalTensor_ofPadicSingle_self]
      right_inv := fun z => by
        change primeMapOfAway ξ b v (padicEvalTensor p v (ξ.1.symm (single z))) = z
        rw [← tateEval_awayFrame_eq hp ξ b v, LinearEquiv.apply_symm_apply, hsingle] }

theorem primeEquivOfAway_apply (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (v : PrimeToFinitePlace p) (x : Ql[v] ⊗[ℚ] V) :
    letI := scalarExtensionAlgebraModule B V Ql[v]
    letI := primeTateAlgebraModule (placePrime p v : ℕ) B A T i
    primeEquivOfAway hp ξ b v x = primeMapOfAway ξ b v x := rfl

local notation "PrimeFrame[" ℓ "]" => PrimeWeilHom0Frame ℓ preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T lam B i V ψ

omit [QuasiSeparatedSpace S] in
/-- At an algebraically closed point at which every retained prime is invertible, the `ℓ`-adic
Tate twists at all retained places have integral trivializations. -/
theorem nonempty_twistTrivialization_of_isAlgClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ S) (hΩ : ∀ w : PrimeToFinitePlace p, ((placePrime p w : ℕ) : Ω) ≠ 0)
    (w : PrimeToFinitePlace p) :
    Nonempty (ℤ_[placePrime p w] ≃ₗ[ℤ_[placePrime p w]]
      TateTwist.Integral Γ((Over.mk t).left, ⊤) (placePrime p w)) :=
  ⟨TateTwist.geometricPrimeTwistTrivializationOfNeZero (placePrime p w : ℕ) Ω (hΩ w)⟩

/-- The `ℓ`-adic Weil-compatible frame at a retained place `v` obtained by restricting an away
frame, when the `ℓ`-adic Tate twists of the base have integral trivializations at all retained
places. -/
def primeFrameOfAway (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (htw : ∀ w : PrimeToFinitePlace p, Nonempty (ℤ_[placePrime p w] ≃ₗ[ℤ_[placePrime p w]]
      TateTwist.Integral Γ(T.left, ⊤) (placePrime p w)))
    (v : PrimeToFinitePlace p) : PrimeFrame[(placePrime p v : ℕ)] :=
  ⟨primeEquivOfAway hp ξ b v, by
    classical
    let _ := scalarExtensionAlgebraModule B V (PrimeToFiniteAdeles p)
    let _ := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
    let _ := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
    let _ := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T.left, ⊤) hAway
    let _ := scalarExtensionAlgebraModule B V Ql[v]
    let _ := primeTateAlgebraModule (placePrime p v : ℕ) B A T i
    let tw := fun w => (htw w).some
    obtain ⟨τ, hτ⟩ := ξ.2
    let t₀ := TateTwist.primeTwistTrivialization (placePrime p v : ℕ) (tw v)
    let g := TateTwist.AwayPlace.twistEval Γ(T.left, ⊤) p v (τ 1)
    have hτa : ∀ (a : PrimeToFiniteAdeles p) (w : PrimeToFinitePlace p),
        TateTwist.AwayPlace.twistEval Γ(T.left, ⊤) p w (τ a) =
          padicEval p w a • TateTwist.AwayPlace.twistEval Γ(T.left, ⊤) p w (τ 1) := by
      intro a w
      have h1 : τ a = TateTwist.Divisibility.primeToFiniteAdeleAction Γ(T.left, ⊤) hAway a
          (τ 1) := by
        have := τ.map_smul a 1
        rwa [smul_eq_mul, mul_one] at this
      rw [h1, TateTwist.AwayPlace.twistEval_primeToFiniteAdeleAction _ _ hp hAway]
    have hc : t₀.symm g ≠ 0 := by
      intro h0
      have hg0 : g = 0 := by rw [← t₀.apply_symm_apply g, h0, map_zero]
      have hτe : τ (awayIdempotent p v) = 0 := by
        apply TateTwist.AwayPlace.ext_twistEval tw
        intro w
        rw [hτa, map_zero]
        by_cases hwv : w = v
        · subst hwv
          change _ • g = _
          rw [hg0, smul_zero]
        · rw [padicEval_awayIdempotent_of_ne p hwv, zero_smul]
      have h1 := congrArg (padicEval p v) ((LinearEquiv.map_eq_zero_iff τ).mp hτe)
      rw [padicEval_awayIdempotent_self, map_zero] at h1
      exact one_ne_zero h1
    refine (formCompatible_iff _ _ _ t₀).mpr ⟨Units.mk0 _ hc, fun x y => ?_⟩
    have happ : ∀ z, primeEquivOfAway hp ξ b v z = tateEval v (ξ.1 (ofPadicSingle p b v z)) :=
      fun _ => rfl
    rw [happ, happ, ← twistEval_awayAdelicWeilAlongHom0BilinearMap (hAway := hAway), hτ]
    have h2 := hτa (ψ.baseChange (PrimeToFiniteAdeles p) (ofPadicSingle p b v x)
      (ofPadicSingle p b v y)) v
    rw [h2, padicEval_baseChange, padicEvalTensor_ofPadicSingle_self,
      padicEvalTensor_ofPadicSingle_self, Units.val_mk0, mul_comm, ← smul_eq_mul, map_smul,
      LinearEquiv.apply_symm_apply]⟩

@[simp] theorem primeFrameOfAway_apply (hp : p ≠ 0) (ξ : AwayFrame) (b : Module.Basis κ ℚ V)
    (htw : ∀ w : PrimeToFinitePlace p, Nonempty (ℤ_[placePrime p w] ≃ₗ[ℤ_[placePrime p w]]
      TateTwist.Integral Γ(T.left, ⊤) (placePrime p w)))
    (v : PrimeToFinitePlace p) (x : Ql[v] ⊗[ℚ] V) :
    (primeFrameOfAway hp ξ b htw v).1 x = tateEval v (ξ.1 (ofPadicSingle p b v x)) := rfl

/-- If an away frame carries the finite-adelic span of a lattice exactly onto the integral away
Tate module, then its `ℓ`-adic map at each retained place carries the `ℤ_ℓ`-span of the lattice
exactly onto the integral `ℓ`-adic Tate module. -/
theorem primeMapOfAway_mem_integralImage_iff (hp : p ≠ 0) (ξ : AwayFrame)
    (b : Module.Basis κ ℚ V) (Lat : Submodule ℤ V)
    (hξ : ∀ y, ξ.1 y ∈ GroupScheme.Tate.AwayPlace.awayIntegralImage A.toGrp T p ↔
      y ∈ awayIntegralSource p Lat)
    (v : PrimeToFinitePlace p) (x : Ql[v] ⊗[ℚ] V) :
    primeMapOfAway ξ b v x ∈
        GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ Ql[v] V 1) Lat := by
  have h := hξ (ofPadicSingle p b v x)
  rw [GroupScheme.Tate.AwayPlace.mem_awayIntegralImage, mem_awayIntegralSource] at h
  constructor
  · intro hx
    have h3 := h.mp fun w => by
      by_cases hwv : w = v
      · subst hwv
        exact hx
      · rw [awayFrame_ofPadicSingle hp ξ b v x w hwv]
        exact zero_mem _
    have h4 := h3 v
    rwa [padicEvalTensor_ofPadicSingle_self] at h4
  · intro hx
    exact h.mpr (fun w => by
      by_cases hwv : w = v
      · subst hwv
        rwa [padicEvalTensor_ofPadicSingle_self]
      · rw [padicEvalTensor_ofPadicSingle_of_ne p b hwv]
        exact zero_mem _) v

end Restriction

section Geometric

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable {p : ℕ} {preservation : pullbackTensorComparisonIsIsoStatement.{0}}
  {composition : PullbackTensorCompositionStatement.{0}}
  {unitCoherence : PullbackTensorUnitCoherenceStatement.{0}}
  {associativity : ExplicitPullbackTensorAssociativityStatement.{0}}
  {comparison : TensorMonoidalLeftUnitorComparisonStatement.{0}}
  {symmetry : PullbackTensorSymmetryStatement.{0}}
  {stability : PicardZeroPullbackStatement.{0}}
  {S : Scheme.{0}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  {hA : HasDualScheme A} {geometryA : DualSchemeGeometry A hA}
  {MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA))}
  {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry)}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {B : Type v} [Ring B] [Algebra ℚ B] {i : B →ₐ[ℚ] Rationalization.End A}
  {V : Type w} [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  {ψ : LinearMap.BilinForm ℚ V} {κ : Type*} [Fintype κ]

/-- At a point `s : Spec Ω ⟶ S`, the `ℓ`-adic frame obtained from an away frame that is
integral for a lattice is integral for the same lattice. -/
theorem primeFrameOfAway_isIntegralFor (hp : p ≠ 0) {Ω : Type} [Field Ω]
    {s : Spec (.of Ω) ⟶ S}
    (ξ : AwayWeilHom0Frame p hAway preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility (Over.mk s) lam
      B i V ψ)
    (b : Module.Basis κ ℚ V)
    (htw : ∀ w : PrimeToFinitePlace p, Nonempty (ℤ_[placePrime p w] ≃ₗ[ℤ_[placePrime p w]]
      TateTwist.Integral Γ((Over.mk s).left, ⊤) (placePrime p w)))
    (Lat : Submodule ℤ V)
    (hξ : ∀ y, ξ.1 y ∈ GroupScheme.Tate.AwayPlace.awayIntegralImage A.toGrp (Over.mk s) p ↔
      y ∈ awayIntegralSource p Lat)
    (v : PrimeToFinitePlace p) :
    PrimeWeilHom0Frame.IsIntegralFor preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility
      (placePrime p v : ℕ) lam (primeFrameOfAway hp ξ b htw v) Lat :=
  fun x => primeMapOfAway_mem_integralImage_iff hp ξ b Lat hξ v x

end Geometric

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
