import Langlands.AbelianScheme.Tate.InvariantRationalPairingStatement
import Langlands.AbelianScheme.Tate.WeilPrimeRationalPolarizationNondegeneracyProof
import Langlands.AbelianScheme.Tate.WeilGeometricTransportProof
import Langlands.AbelianScheme.Tate.TwistRankProof
import Langlands.AbelianScheme.Tate.TwistMonodromyUnits
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.PolarizationCriterion
import Langlands.AbelianScheme.PolarizedFiniteLevel.AlgebraicallyClosedFieldPolarizationDivisionProof
import Langlands.AbelianScheme.FieldAmpleExistenceProof
import Langlands.AlgebraicGeometry.Picard.FieldBaseChangeAmpleProof
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof
import Langlands.AlgebraicGeometry.Picard.MumfordBundlePicardZeroProof
import Langlands.AlgebraicGeometry.Picard.PicardZeroUniversalBaseChangeProof
import Langlands.AlgebraicGeometry.Picard.PicardZeroPullbackProof
import Langlands.AlgebraicGeometry.Modules.PullbackTensorCompatibilityProofs
import Langlands.AlgebraicGeometry.Modules.PullbackTensorUnitProofs
import Langlands.AlgebraicGeometry.Modules.ExplicitPullbackTensorAssociativityProofs
import Langlands.AlgebraicGeometry.Modules.TensorMonoidalComparisonProofs
import Langlands.AlgebraicGeometry.Picard.DualAbelianBaseChangeProof
import Langlands.AlgebraicGeometry.Picard.PolarizationBaseChangeProof
import Langlands.AlgebraicGeometry.Picard.FiniteWeilTransitionProof

/-! # An invariant nondegenerate pairing on the rational Tate module: proof -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! ### Monodromy on roots of unity coming from the base -/

namespace Langlands.TateTwist.Geometry

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

/-- A point of a finite étale object over `Spec Ω` that factors through a section over the
base is fixed by every element of the fundamental group. -/
theorem act_comp_baseSection {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S) (hfin : ∀ Y : Cover S, Finite (Fiber s Y))
    (Y : Over S) [IsFinite Y.hom] [Etale Y.hom]
    (g : FundamentalGroup s hfin) (σ : Over.mk (𝟙 S) ⟶ Y) :
    act s hfin Y g ((Over.homMk s (by simp) : Over.mk s ⟶ Over.mk (𝟙 S)) ≫ σ) =
      (Over.homMk s (by simp) : Over.mk s ⟶ Over.mk (𝟙 S)) ≫ σ := by
  have : IsFinite (Over.mk (𝟙 S)).hom := inferInstanceAs (IsFinite (𝟙 S))
  have : Etale (Over.mk (𝟙 S)).hom := inferInstanceAs (Etale (𝟙 S))
  rw [act_naturality]
  congr 1
  apply Over.OverMorphism.ext
  have h₁ := Over.w (act s hfin (Over.mk (𝟙 S)) g
    (Over.homMk s (by simp) : Over.mk s ⟶ Over.mk (𝟙 S)))
  have h₂ := Over.w (Over.homMk s (by simp) : Over.mk s ⟶ Over.mk (𝟙 S))
  exact (Category.comp_id _).symm.trans (h₁.trans (h₂.symm.trans (Category.comp_id _)))

variable {L Ω : Type u} [Field L] [Field Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of L))
  (hfin : ∀ Y : Cover (Spec (.of L)), Finite (Fiber s Y))
  (n : ℕ) [NeZero n] [IsFinite (mu (Spec (.of L)) n).X.hom]
  [Etale (mu (Spec (.of L)) n).X.hom]

/-- If the base field contains a primitive `n`-th root of unity, geometric monodromy acts
trivially on the `n`-th roots of unity at a geometric point. -/
theorem levelMonodromy_eq_self_of_isPrimitiveRoot {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (g : FundamentalGroup s hfin) (z : TateTwist.Level Ω n) :
    levelMonodromy s hfin n g z = z := by
  let S := Spec (CommRingCat.of L)
  let iL : L →+* Γ(S, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
  let ψ : L →+* Ω :=
    (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom.comp (s.appTop.hom.comp iL)
  have : Nontrivial Γ(S, ⊤) :=
    RingHom.domain_nontrivial (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
  have hζS : IsPrimitiveRoot (iL ζ) n := hζ.map_of_injective iL.injective
  let σ : Over.mk (𝟙 S) ⟶ (mu S n).X :=
    (mu.pointsEquiv S n (Over.mk (𝟙 S))).symm hζS.toRootsOfUnity
  let a : Over.mk s ⟶ Over.mk (𝟙 S) := Over.homMk s (by simp)
  let z₀ : TateTwist.Level Ω n := mu.levelEquiv n s (Additive.ofMul (a ≫ σ))
  have hfix : levelMonodromy s hfin n g z₀ = z₀ := by
    change levelMonodromy s hfin n g (mu.levelEquiv n s (Additive.ofMul (a ≫ σ))) =
      mu.levelEquiv n s (Additive.ofMul (a ≫ σ))
    rw [levelMonodromy_kernel, toMul_ofMul, act_comp_baseSection]
  have hpoint : mu.pointsEquiv S n (Over.mk s) (a ≫ σ) =
      restrictRootsOfUnity a.left.appTop.hom n hζS.toRootsOfUnity := by
    rw [mu.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
  have hval : (((Additive.toMul z₀ : rootsOfUnity n Ω) : Ωˣ) : Ω) = ψ ζ := by
    change ((((MulEquiv.restrictRootsOfUnity
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv n)
        (mu.pointsEquiv S n (Over.mk s) (a ≫ σ)) : rootsOfUnity n Ω) : Ωˣ) : Ω) = ψ ζ
    rw [hpoint]
    rfl
  have hprim : IsPrimitiveRoot ((Additive.toMul z₀ : rootsOfUnity n Ω) : Ωˣ) n := by
    rw [← IsPrimitiveRoot.coe_units_iff, hval]
    exact hζ.map_of_injective ψ.injective
  obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_mem_rootsOfUnity (Additive.toMul z).property
  have hz : z = k • z₀ := by
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hk.symm
  rw [hz, map_nsmul, hfix]

end Langlands.TateTwist.Geometry

/-! ### Equivariance of the prime-adic Weil pairing along a homomorphism -/

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme Langlands.AlgebraicGeometry.FiniteEtale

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
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
  (hfin : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{u})
  (p : ℕ) [Fact p.Prime] (hu : ∀ m : ℕ, IsUnit ((p ^ m : ℕ) : Γ(S, ⊤)))
  [hμfin : ∀ m : ℕ, IsFinite (mu S (p ^ m)).X.hom]
  [hμet : ∀ m : ℕ, Etale (mu S (p ^ m)).X.hom]

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "levelPair" => finiteWeilLevelBilinearMap preservation composition unitCoherence
  associativity comparison symmetry stability hA MA evaluationA

/-- When monodromy fixes the prime-power roots of unity at the geometric point, the finite
Weil pairing at level `p ^ m` is invariant under simultaneous monodromy of both arguments. -/
theorem finiteWeilLevelBilinearMap_levelMonodromy
    (htw : ∀ (m : ℕ) (g : FundamentalGroup s hfin) (z : TateTwist.Level Ω (p ^ m)),
      TateTwist.Geometry.levelMonodromy s hfin (p ^ m) g z = z)
    (m : ℕ) (g : FundamentalGroup s hfin)
    (x : Tate.Level A (Over.mk s) (p ^ m)) (y : Tate.Level (DA) (Over.mk s) (p ^ m)) :
    levelPair (p ^ m) (Over.mk s)
        (Tate.levelMonodromy s hfin htor A (p ^ m) (pow_pos (Fact.out : p.Prime).pos m)
          (hu m) g x)
        (Tate.levelMonodromy s hfin htor (DA) (p ^ m) (pow_pos (Fact.out : p.Prime).pos m)
          (hu m) g y) =
      levelPair (p ^ m) (Over.mk s) x y := by
  have key := levelTransport_finiteWeilLevelBilinearMap preservation composition
    unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
    htor (p ^ m) (pow_pos (Fact.out : p.Prime).pos m) (hu m) g.asIso x y
  rw [TateTwist.Geometry.levelTransport_aut, htw, Tate.levelTransport_aut,
    Tate.levelTransport_aut] at key
  have hinj : Function.Injective
      (TateTwist.levelMap (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom (p ^ m)) := by
    intro a b h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have h' := congrArg
      (fun w : TateTwist.Level Ω (p ^ m) => (((Additive.toMul w : rootsOfUnity _ Ω) : Ωˣ) : Ω)) h
    exact (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.injective h'
  exact hinj key.symm

local notation "primeAlong" => primeWeilAlongHomBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility (Over.mk s) p
local notation "rationalAlong" => primeRationalWeilAlongHomBilinearMap preservation
  composition unitCoherence associativity comparison symmetry stability hA geometryA MA
  evaluationA compatibility (Over.mk s) p

/-- Under the same hypothesis, the integral prime-adic Weil pairing along a homomorphism to
the dual is invariant under the prime-adic monodromy. -/
theorem primeWeilAlongHomBilinearMap_monodromyMap
    (htw : ∀ (m : ℕ) (g : FundamentalGroup s hfin) (z : TateTwist.Level Ω (p ^ m)),
      TateTwist.Geometry.levelMonodromy s hfin (p ^ m) g z = z)
    (lam : A ⟶ DA) (g : FundamentalGroup s hfin)
    (x y : Tate.PrimeAdic.Integral A (Over.mk s) p) :
    primeAlong lam (Tate.PrimeAdic.monodromyMap s hfin htor A p hu g x)
        (Tate.PrimeAdic.monodromyMap s hfin htor A p hu g y) =
      primeAlong lam x y := by
  apply Subtype.ext
  funext m
  have hy := Tate.levelMonodromy_map s hfin htor A (p ^ m)
    (pow_pos (Fact.out : p.Prime).pos m) (hu m) lam g (y.val m)
  change levelPair (p ^ m) (Over.mk s)
      (Tate.levelMonodromy s hfin htor A (p ^ m) (pow_pos (Fact.out : p.Prime).pos m)
        (hu m) g (x.val m))
      (Tate.levelMap (Over.mk s) lam (p ^ m)
        (Tate.levelMonodromy s hfin htor A (p ^ m) (pow_pos (Fact.out : p.Prime).pos m)
          (hu m) g (y.val m))) =
    levelPair (p ^ m) (Over.mk s) (x.val m) (Tate.levelMap (Over.mk s) lam (p ^ m) (y.val m))
  rw [← hy]
  exact finiteWeilLevelBilinearMap_levelMonodromy preservation composition unitCoherence
    associativity comparison symmetry stability hA geometryA MA evaluationA s hfin htor p hu
    htw m g (x.val m) (Tate.levelMap (Over.mk s) lam (p ^ m) (y.val m))

/-- Under the same hypothesis, the rational prime-adic Weil pairing along a homomorphism to
the dual is invariant under the rational prime-adic monodromy. -/
theorem primeRationalWeilAlongHomBilinearMap_rationalMonodromyMap
    (htw : ∀ (m : ℕ) (g : FundamentalGroup s hfin) (z : TateTwist.Level Ω (p ^ m)),
      TateTwist.Geometry.levelMonodromy s hfin (p ^ m) g z = z)
    (lam : A ⟶ DA) (g : FundamentalGroup s hfin)
    (x y : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    rationalAlong lam (Tate.PrimeAdic.rationalMonodromyMap s hfin htor A p hu g x)
        (Tate.PrimeAdic.rationalMonodromyMap s hfin htor A p hu g y) =
      rationalAlong lam x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      rw [Tate.PrimeAdic.rationalMonodromyMap_tmul, Tate.PrimeAdic.rationalMonodromyMap_tmul,
        primeRationalWeilAlongHomBilinearMap_tmul, primeRationalWeilAlongHomBilinearMap_tmul,
        Tate.PrimeAdic.monodromy_apply, Tate.PrimeAdic.monodromy_apply,
        primeWeilAlongHomBilinearMap_monodromyMap preservation composition unitCoherence
          associativity comparison symmetry stability hA geometryA MA evaluationA compatibility
          s hfin htor p hu htw lam g x y]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

end Langlands.AbelianScheme

/-! ### The invariant form -/

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.GroupScheme

/-- Over a field containing the `ℓ`-power roots of unity, the Weil pairing along the Mumford
polarization of an ample line bundle, made `ℚ_ℓ`-valued by a trivialization of the rank-one
twist, is a monodromy-invariant nondegenerate form on the rational Tate module. -/
theorem invariantRationalPairing : InvariantRationalPairingStatement.{u} := by
  intro L _ A ℓ _ hroots Ω _ _ s hu
  let P : PolarizedFiniteLevel.Prerequisites.{u} :=
    ⟨pullbackTensorComparisonIsIso, mumfordBundlePicardZero, picardZeroUniversalBaseChange,
      picardZeroPullback, pullbackTensorComposition, pullbackTensorUnitCoherence,
      explicitPullbackTensorAssociativity, tensorMonoidalLeftUnitorComparison,
      pullbackTensorSymmetry, dualAbelianBaseChange, polarizationBaseChange⟩
  let W := PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A
  obtain ⟨M, hM⟩ := GroupScheme.fieldAmpleExistence L A.toGrp A.smooth A.proper
    A.geometricallyConnected
  have hgeom : PolarizedFiniteLevel.GeometricallyAmpleBundle A M :=
    fun K _ _ t => fieldBaseChangeAmple L K t A.X.left A.X.hom M hM
  let lam := PolarizedFiniteLevel.lineBundleMumford P A W M
  have hpol : W.IsPolarization P lam :=
    PolarizedFiniteLevel.isPolarization_of_nsmul_mumford P A
      PolarizedFiniteLevel.algebraicallyClosedFieldPolarizationDivision W lam 1 one_pos M
      hgeom (one_nsmul _)
  have hℓΩ : (ℓ : Ω) ≠ 0 := by
    have h := (hu 1).map ((Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom.comp s.appTop.hom)
    rw [map_natCast, pow_one] at h
    exact h.ne_zero
  let e := primeRationalWeilAlongHomBilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
    W.evaluation relativeFiniteWeilTransition (Over.mk s) ℓ lam
  have hnd : e.Nondegenerate :=
    primeRationalPolarizationWeilNondegeneracy P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      relativeFiniteWeilTransition (Spec (CommRingCat.of L)) A W.hasDual W.geometry
      W.inverseBundle W.evaluation lam hpol Ω s ℓ hℓΩ
  obtain ⟨r⟩ := TateTwist.integralRankOne Ω ℓ inferInstance hℓΩ
  let c : TateTwist.Integral Γ((Over.mk s).left, ⊤) ℓ ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
    (TateTwist.mapEquiv ℓ
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv).trans r.symm
  let φ : TateTwist.Rational Γ((Over.mk s).left, ⊤) ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ c).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ])
  have : ∀ m : ℕ, IsFinite (mu (Spec (CommRingCat.of L)) (ℓ ^ m)).X.hom := fun m =>
    TateTwist.Geometry.InvertibleOrders.finite _ (ℓ ^ m)
      (pow_pos (Fact.out : ℓ.Prime).pos m) (hu m)
  have : ∀ m : ℕ, Etale (mu (Spec (CommRingCat.of L)) (ℓ ^ m)).X.hom := fun m =>
    TateTwist.Geometry.InvertibleOrders.etale _ (ℓ ^ m)
      (pow_pos (Fact.out : ℓ.Prime).pos m) (hu m)
  have htw : ∀ (m : ℕ) (g : FundamentalGroup s (geometricFiberFinite s))
      (z : TateTwist.Level Ω (ℓ ^ m)),
      TateTwist.Geometry.levelMonodromy s (geometricFiberFinite s) (ℓ ^ m) g z = z := by
    intro m g z
    have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero⟩
    obtain ⟨ζ, hζ⟩ := hroots m
    exact TateTwist.Geometry.levelMonodromy_eq_self_of_isPrimitiveRoot s
      (geometricFiberFinite s) (ℓ ^ m) hζ g z
  refine ⟨e.compr₂ φ.toLinearMap, ⟨fun x hx => hnd.1 x fun y => ?_,
    fun y hy => hnd.2 y fun x => ?_⟩, fun g x y => ?_⟩
  · exact (LinearEquiv.map_eq_zero_iff φ).mp (hx y)
  · exact (LinearEquiv.map_eq_zero_iff φ).mp (hy x)
  · change φ (e _ _) = φ (e x y)
    congr 1
    exact primeRationalWeilAlongHomBilinearMap_rationalMonodromyMap P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      W.hasDual W.geometry W.inverseBundle W.evaluation relativeFiniteWeilTransition s
      (geometricFiberFinite s) torsionFiniteEtale ℓ hu htw lam g x y

end Langlands.AbelianScheme.Tate.PrimeAdic
