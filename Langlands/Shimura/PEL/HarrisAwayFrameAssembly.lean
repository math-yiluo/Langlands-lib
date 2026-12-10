import Langlands.Shimura.PEL.HarrisKottwitzAssembleWeilFrame
import Langlands.AbelianScheme.Tate.AwayPlaceCoordinates

/-! # Assembling an away Weil frame from `ℓ`-adic frames at all retained places -/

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

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Global.PrimeToFiniteAdeleCoordinates Langlands.AbelianScheme Langlands.Shimura.PEL

variable (p : ℕ)

section Source

variable (B : Type v) [Ring B] [Algebra ℚ B]
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]

/-- Evaluation of the tensor algebra `B ⊗ 𝔸^p_f` at a retained place. -/
def tensorPadicEval (v : PrimeToFinitePlace p) :
    B ⊗[ℚ] PrimeToFiniteAdeles p →ₐ[ℚ] B ⊗[ℚ] ℚ_[placePrime p v] :=
  Algebra.TensorProduct.map (AlgHom.id ℚ B) (padicEval p v)

@[simp] theorem tensorPadicEval_tmul (v : PrimeToFinitePlace p) (d : B)
    (a : PrimeToFiniteAdeles p) :
    tensorPadicEval p B v (d ⊗ₜ[ℚ] a) = d ⊗ₜ[ℚ] padicEval p v a := rfl

/-- The `ℓ`-adic evaluation of source tensors is semilinear for the tensor-algebra actions. -/
theorem padicEvalTensor_scalarExtensionAlgebraAction (v : PrimeToFinitePlace p)
    (b : B ⊗[ℚ] PrimeToFiniteAdeles p) (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    padicEvalTensor p v (scalarExtensionAlgebraAction B V (PrimeToFiniteAdeles p) b x) =
      scalarExtensionAlgebraAction B V ℚ_[placePrime p v] (tensorPadicEval p B v b)
        (padicEvalTensor p v x) := by
  induction b using TensorProduct.inductionOn with
  | tmul d a =>
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      rw [tensorPadicEval_tmul, scalarExtensionAlgebraAction_tmul]
      simp only [padicEvalTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul,
        scalarExtensionAlgebraAction_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add b c hb hc => simp only [map_add, LinearMap.add_apply, hb, hc]

/-- The `ℓ`-adic evaluation of the base-changed form is the base-changed form of the
evaluations. -/
theorem padicEval_baseChange (ψ : LinearMap.BilinForm ℚ V) (v : PrimeToFinitePlace p)
    (x y : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    padicEval p v (ψ.baseChange (PrimeToFiniteAdeles p) x y) =
      ψ.baseChange ℚ_[placePrime p v] (padicEvalTensor p v x) (padicEvalTensor p v y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul c y =>
      simp only [LinearMap.BilinForm.baseChange_tmul, padicEvalTensor, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, map_smul, map_mul]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

end Source

section Tate

variable {S : Scheme.{u}} (A : AbelianScheme S) (T : Over S)
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

/-- The `ℓ`-adic Tate coordinate is semilinear for the tensor-algebra actions. -/
theorem tateEval_primeToFiniteAdeleAlgebraAction (hp : p ≠ 0) (v : PrimeToFinitePlace p)
    (b : B ⊗[ℚ] PrimeToFiniteAdeles p) (x : Tate.RationalAway A T p) :
    GroupScheme.Tate.AwayPlace.tateEval A.toGrp T p v
        (Tate.primeToFiniteAdeleAlgebraAction A T hAway i b x) =
      primeTateAlgebraAction (placePrime p v) B A T i (tensorPadicEval p B v b)
        (GroupScheme.Tate.AwayPlace.tateEval A.toGrp T p v x) := by
  induction b using TensorProduct.inductionOn with
  | tmul d a =>
    rw [Tate.primeToFiniteAdeleAlgebraAction_tmul, tensorPadicEval_tmul,
      primeTateAlgebraAction_tmul]
    change GroupScheme.Tate.AwayPlace.tateEval A.toGrp T p v
        (Tate.rationalHomMap T (fun n => Nat.Coprime n p) (i d).asHom
          (GroupScheme.Tate.primeToFiniteAdeleAction A.toGrp T hAway a x)) = _
    rw [Tate.AwayPlace.tateEval_homMap,
      GroupScheme.Tate.AwayPlace.tateEval_primeToFiniteAdeleAction A.toGrp T p hp hAway]
  | add b c hb hc => simp only [map_add, LinearMap.add_apply, hb, hc]

end Tate

section Frame

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u}) (T : Over S)

variable (lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry))
  {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "awayForm" => awayAdelicWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T lam hAway
local notation "primeForm[" ℓ "]" => primeRationalWeilAlongHom0BilinearMap preservation
  composition unitCoherence associativity comparison symmetry stability hA geometryA MA
  evaluationA compatibility T ℓ lam
local notation "tateEval" => GroupScheme.Tate.AwayPlace.tateEval A.toGrp T p

/-- The `ℓ`-adic twist coordinate of the away Weil form is the `ℓ`-adic Weil form of the
`ℓ`-adic Tate coordinates. -/
theorem twistEval_awayAdelicWeilAlongHom0BilinearMap (v : PrimeToFinitePlace p)
    (x y : Tate.RationalAway A T p) :
    TateTwist.AwayPlace.twistEval Γ(T.left, ⊤) p v (awayForm x y) =
      primeForm[(placePrime p v : ℕ)] (tateEval v x) (tateEval v y) := by
  change TateTwist.Divisibility.rationalAwayToPrime Γ(T.left, ⊤) (placePrime p v) p
      (coprime_placePrime p v)
      (rationalWeilBilinearMap preservation composition unitCoherence associativity comparison
        symmetry stability hA MA evaluationA compatibility T (fun n => Nat.Coprime n p) x
        (Tate.rationalHomMap T (fun n => Nat.Coprime n p) lam y)) = _
  rw [rationalAwayToPrime_rationalWeilBilinearMap, primeRationalWeilAlongHom0BilinearMap_apply]
  congr 1
  exact Tate.AwayPlace.tateEval_homMap T p lam v y

variable (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)
  {κ : Type*} [Fintype κ] (b : Module.Basis κ ℚ V)

local notation "PrimeFrame[" ℓ "]" => PrimeWeilHom0Frame ℓ preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T lam B i V ψ
local notation "Lat[" ℓ "]" => Algebra.PadicLattice.padicSpan ℓ
  (TensorProduct.mk ℚ ℚ_[ℓ] V 1) (Submodule.span ℤ (Set.range b))

/-- A family of `ℓ`-adic Weil-compatible frames, one at each place retained away from `p`,
carrying the lattice spanned by `b` onto the integral `ℓ`-adic Tate module at almost every
place, together with integral trivializations of the `ℓ`-adic Tate twists and a
prime-to-`p` finite-adelic unit through which the frames transport the reference form. -/
structure AwayFrameFamily where
  /-- The `ℓ`-adic frames. -/
  frame : ∀ v : PrimeToFinitePlace p, PrimeFrame[(placePrime p v : ℕ)]
  /-- Almost all frames carry the basis lattice onto the integral Tate module. -/
  integral : ∀ᶠ v in cofinite, ∀ x, (frame v).1 x ∈
      GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T (placePrime p v) ↔
    x ∈ Lat[(placePrime p v : ℕ)]
  /-- Integral trivializations of the `ℓ`-adic Tate twists. -/
  twist : ∀ v : PrimeToFinitePlace p,
    ℤ_[placePrime p v] ≃ₗ[ℤ_[placePrime p v]] TateTwist.Integral Γ(T.left, ⊤) (placePrime p v)
  /-- The adelic unit relating the form transport to the twist trivializations. -/
  scale : (PrimeToFiniteAdeles p)ˣ
  /-- Each frame transports the reference form through the scaled twist trivialization. -/
  form : ∀ (v : PrimeToFinitePlace p) (x y : ℚ_[placePrime p v] ⊗[ℚ] V),
    primeForm[(placePrime p v : ℕ)] ((frame v).1 x) ((frame v).1 y) =
      TateTwist.primeTwistTrivialization (placePrime p v) (twist v)
        (padicEval p v scale * ψ.baseChange ℚ_[placePrime p v] x y)

namespace AwayFrameFamily

variable {p preservation composition unitCoherence associativity comparison symmetry stability
  hA geometryA MA evaluationA compatibility T lam B i V ψ b}

variable (F : AwayFrameFamily p preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam
  B i V ψ b)

/-- The away Tate vector whose `ℓ`-adic coordinates are the frame images of the coordinates of
a source tensor. -/
def tateMap (x : PrimeToFiniteAdeles p ⊗[ℚ] V) : Tate.RationalAway A T p :=
  GroupScheme.Tate.AwayPlace.ofTate A.toGrp T p
    (fun v => (F.frame v).1 (padicEvalTensor p v x))
    (by
      filter_upwards [padicEventuallyIntegral_padicEvalTensor p b x, F.integral] with v hv1 hv2
      exact (hv2 _).mpr hv1)

@[simp] theorem tateEval_tateMap (v : PrimeToFinitePlace p) (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    tateEval v (F.tateMap x) = (F.frame v).1 (padicEvalTensor p v x) :=
  GroupScheme.Tate.AwayPlace.tateEval_ofTate A.toGrp T p _ _ v

/-- The source tensor whose `ℓ`-adic coordinates are the frame preimages of the coordinates of
an away Tate vector. -/
def sourceMap (y : Tate.RationalAway A T p) : PrimeToFiniteAdeles p ⊗[ℚ] V :=
  ofPadic p b (fun v => (F.frame v).1.symm (tateEval v y))
    (by
      filter_upwards [GroupScheme.Tate.AwayPlace.eventually_tateEval_mem A.toGrp T p y,
        F.integral] with v hv1 hv2
      exact (hv2 _).mp (by rw [LinearEquiv.apply_symm_apply]; exact hv1))

@[simp] theorem padicEvalTensor_sourceMap (v : PrimeToFinitePlace p)
    (y : Tate.RationalAway A T p) :
    padicEvalTensor p v (F.sourceMap y) = (F.frame v).1.symm (tateEval v y) :=
  padicEvalTensor_ofPadic p b _ _ v

/-- The assembled tensor-linear isomorphism of away Tate modules. -/
def tateEquiv (hp : p ≠ 0) :
    letI := scalarExtensionAlgebraModule B V (PrimeToFiniteAdeles p)
    letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
    (PrimeToFiniteAdeles p ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] PrimeToFiniteAdeles p] Tate.RationalAway A T p :=
  letI := scalarExtensionAlgebraModule B V (PrimeToFiniteAdeles p)
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  { toFun := F.tateMap
    invFun := F.sourceMap
    map_add' := fun x y => GroupScheme.Tate.AwayPlace.ext_tateEval A.toGrp T p fun v => by
      rw [map_add, tateEval_tateMap, tateEval_tateMap, tateEval_tateMap, map_add, map_add]
    map_smul' := fun c x => GroupScheme.Tate.AwayPlace.ext_tateEval A.toGrp T p fun v => by
      change tateEval v (F.tateMap (scalarExtensionAlgebraAction B V _ c x)) =
        tateEval v (Tate.primeToFiniteAdeleAlgebraAction A T hAway i c (F.tateMap x))
      rw [tateEval_primeToFiniteAdeleAlgebraAction p A T B i hAway hp, tateEval_tateMap,
        tateEval_tateMap, padicEvalTensor_scalarExtensionAlgebraAction]
      exact (F.frame v).1.map_smul _ _
    left_inv := fun x => ext_padicEvalTensor p b fun v => by
      rw [padicEvalTensor_sourceMap, tateEval_tateMap, LinearEquiv.symm_apply_apply]
    right_inv := fun y => GroupScheme.Tate.AwayPlace.ext_tateEval A.toGrp T p fun v => by
      rw [tateEval_tateMap, padicEvalTensor_sourceMap, LinearEquiv.apply_symm_apply] }

local notation "AwayFrame" => AwayWeilHom0Frame p hAway preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam
  B i V ψ

/-- The away Weil-compatible frame assembled from the `ℓ`-adic frames. -/
def assemble (hp : p ≠ 0) : AwayFrame :=
  letI := scalarExtensionAlgebraModule B V (PrimeToFiniteAdeles p)
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T.left, ⊤) hAway
  ⟨F.tateEquiv hAway hp, (LinearEquiv.smulOfUnit F.scale).trans
      (TateTwist.AwayPlace.twistTrivialization F.twist hp hAway), fun x y =>
    TateTwist.AwayPlace.ext_twistEval F.twist fun v => by
      rw [twistEval_awayAdelicWeilAlongHom0BilinearMap]
      change primeForm[(placePrime p v : ℕ)] (tateEval v (F.tateMap x))
          (tateEval v (F.tateMap y)) =
        TateTwist.AwayPlace.twistEval Γ(T.left, ⊤) p v
          (TateTwist.AwayPlace.twistTrivialization F.twist hp hAway
            (F.scale • ψ.baseChange (PrimeToFiniteAdeles p) x y))
      rw [tateEval_tateMap, tateEval_tateMap, F.form,
        TateTwist.AwayPlace.twistEval_twistTrivialization, Units.smul_def, smul_eq_mul,
        map_mul (padicEval p v), padicEval_baseChange]⟩

/-- The `ℓ`-adic coordinates of the assembled frame are the given frames. -/
theorem tateEval_assemble (hp : p ≠ 0) (v : PrimeToFinitePlace p)
    (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    tateEval v ((F.assemble hAway hp).1 x) = (F.frame v).1 (padicEvalTensor p v x) :=
  F.tateEval_tateMap v x

end AwayFrameFamily

end Frame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
