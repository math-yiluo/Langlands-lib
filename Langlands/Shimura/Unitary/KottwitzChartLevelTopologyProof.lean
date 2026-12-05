import Langlands.Shimura.Unitary.KottwitzTestDatumInputStatements
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # The topology of the hyperspecial and extension levels -/

noncomputable section

open NumberField Topology
open scoped NNReal TensorProduct

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

/-- The similitude equation identifies the subgroup with a closed subspace of the
unit group when the scalar map is a closed embedding. -/
private theorem isClosedEmbedding_underlyingUnit {S B : Type*} [CommRing S] [Ring B]
    [Algebra S B] [TopologicalSpace S] [TopologicalSpace B] [T1Space S] [T2Space B]
    [ContinuousMul S] [ContinuousMul B] (τ : AlgebraInvolution S B) (hτ : Continuous τ)
    (hS : IsClosedEmbedding (algebraMap S B)) : IsClosedEmbedding τ.underlyingUnit := by
  let scalar : Sˣ →* Bˣ := AlgebraInvolution.scalarUnits
  have hscalar : IsClosedEmbedding scalar := hS.units_map
  let norm (x : Bˣ) : Bˣ := x * τ.units x
  have hnorm : Continuous norm := continuous_id.mul <| Units.continuous_iff.mpr
    ⟨hτ.comp Units.continuous_val, hτ.comp Units.continuous_coe_inv⟩
  have hclosed : IsClosed (τ.similitudes : Set (Bˣ × Sˣ)) := by
    rw [show (τ.similitudes : Set (Bˣ × Sˣ)) = {x | norm x.1 = scalar x.2}
      from Set.ext τ.mem_similitudes_iff_units]
    exact isClosed_eq (hnorm.comp continuous_fst) (hscalar.continuous.comp continuous_snd)
  have hgraph : (fun x : Bˣ => (x, norm x)) ∘ τ.underlyingUnit =
      Prod.map id scalar ∘ (Subtype.val : τ.similitudes → Bˣ × Sˣ) := by
    funext g
    exact Prod.ext rfl ((τ.mem_similitudes_iff_units g.val).mp g.property)
  refine IsClosedEmbedding.of_comp (isEmbedding_graph hnorm) ?_
  rw [hgraph]
  exact (IsClosedEmbedding.id.prodMap hscalar).comp hclosed.isClosedEmbedding_subtypeVal

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

section Coefficients

variable {S : Type*} [Field S] [Algebra ℚ S] [Algebra (Padic p) S] [IsScalarTower ℚ (Padic p) S]
variable [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] [ContinuousSMul (Padic p) S]
variable [Module.Finite (Padic p) S] [Module.Finite ℚ A]

private local instance : TopologicalSpace (S ⊗[ℚ] A) := moduleTopology S (S ⊗[ℚ] A)
local instance : IsModuleTopology S (S ⊗[ℚ] A) := ⟨rfl⟩

/-- The integral matrix order is the pullback of a closed unit ball. In the image
of the coordinate map the ball is compact by finite-dimensionality over `ℚ_[p]`. -/
private theorem matrixOrder_isOpen_isCompact (C : GeometricChart c θ)
    (e : S →ₐ[Padic p] PadicAlgCl p) :
    IsOpen (matrixOrder C (e.restrictScalars ℚ) : Set (S ⊗[ℚ] A)) ∧
      IsCompact (matrixOrder C (e.restrictScalars ℚ) : Set (S ⊗[ℚ] A)) := by
  let B := S ⊗[ℚ] A
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing S B
  let : T2Space B := (AlgebraInvolution.coordinateEquiv S
    (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space
  let : ContinuousSMul (Padic p) B := IsScalarTower.continuousSMul S
  let : Module.Finite (Padic p) B := Module.Finite.trans S B
  let : Fintype (K →+* ℂ) := Fintype.ofFinite _
  let coordinates := (C.coordinates.toAlgHom.restrictScalars (Padic p)).comp
    (Algebra.TensorProduct.map e (AlgHom.id ℚ A))
  let f : B →ₗ[Padic p] (((K →+* ℂ) × Fin n × Fin n) → PadicAlgCl p) :=
    { toFun := fun x j => coordinates x j.1 j.2.1 j.2.2
      map_add' := fun x y => by
        funext j
        rw [map_add]
        rfl
      map_smul' := fun r x => by
        funext j
        rw [map_smul]
        rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply AlgebraInvolution.changeCoefficients_injective
      (f := e.restrictScalars ℚ) e.injective
    apply C.coordinates.injective
    funext i k l
    exact congrFun h (i, k, l)
  have hInteger (a : PadicAlgCl p) : a ∈ geometricIntegers p ↔ ‖a‖ ≤ 1 := by
    change (Valued.v a : ℝ≥0) ≤ 1 ↔ ‖a‖ ≤ 1
    rw [← NNReal.coe_le_coe, PadicAlgCl.valuation_coe, NNReal.coe_one]
  have hOrder : (matrixOrder C (e.restrictScalars ℚ) : Set B) =
      f ⁻¹' Metric.closedBall 0 1 := by
    ext x
    change (∀ i k l, C.coordinates (AlgebraInvolution.changeCoefficients
      (e.restrictScalars ℚ) x) i k l ∈ geometricIntegers p) ↔ f x ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [hInteger]
    exact ⟨fun h j => h j.1 j.2.1 j.2.2, fun h i k l => h (i, k, l)⟩
  rw [hOrder]
  refine ⟨(IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage
    f.continuous_of_finiteDimensional, ?_⟩
  let fRange := (LinearEquiv.ofInjective f hf).toContinuousLinearEquiv.toHomeomorph
  let : ProperSpace f.range := FiniteDimensional.proper (Padic p) f.range
  change IsCompact (fRange ⁻¹' Metric.closedBall (0 : f.range) 1)
  exact fRange.isCompact_preimage.mpr (isCompact_closedBall _ _)

/-- A positive-size matrix chart makes the scalar map faithful. The level is the
pullback of the compact open units of the matrix order along the underlying-unit map. -/
private theorem integralLevel_isOpen_isCompact (C : GeometricChart c θ) (hn : 0 < n)
    (e : S →ₐ[Padic p] PadicAlgCl p) :
    IsOpen (integralLevel C (e.restrictScalars ℚ) : Set (σ.rationalInvolution.Points S)) ∧
      IsCompact (integralLevel C (e.restrictScalars ℚ) : Set (σ.rationalInvolution.Points S)) := by
  classical
  let B := S ⊗[ℚ] A
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing S B
  let : T2Space B := (AlgebraInvolution.coordinateEquiv S
    (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space
  let : ContinuousSMul (Padic p) B := IsScalarTower.continuousSMul S
  obtain ⟨i⟩ : Nonempty (K →+* ℂ) := inferInstance
  let k : Fin n := ⟨0, hn⟩
  let F := C.coordinates.toRingHom.comp
    (AlgebraInvolution.changeCoefficients (A := A) (e.restrictScalars ℚ)).toRingHom
  have hOne : (1 : B) ≠ 0 := by
    intro h
    have H := congrArg (fun x : B => F x i k k) h
    simp only [map_one, map_zero, Pi.one_apply, Pi.zero_apply, Matrix.one_apply_eq,
      Matrix.zero_apply, one_ne_zero] at H
  let : Nontrivial B := nontrivial_of_ne 1 0 hOne
  have hScalar : IsClosedEmbedding (algebraMap S B) :=
    LinearMap.isClosedEmbedding_of_injective
      (f := (Algebra.linearMap S B).restrictScalars (Padic p))
      (LinearMap.ker_eq_bot.mpr (algebraMap S B).injective)
  let τ := σ.rationalInvolution.baseChange S
  have hτ : Continuous τ := IsModuleTopology.continuous_of_linearMap τ.linear
  have hι := isClosedEmbedding_underlyingUnit τ hτ hScalar
  obtain ⟨hOpen, hCompact⟩ := matrixOrder_isOpen_isCompact C e
  let O := (matrixOrder C (e.restrictScalars ℚ)).toSubmonoid
  change IsOpen (τ.underlyingUnit ⁻¹' (O.units : Set Bˣ)) ∧
    IsCompact (τ.underlyingUnit ⁻¹' (O.units : Set Bˣ))
  exact ⟨(Submonoid.isOpen_units hOpen).preimage hι.continuous,
    hι.isCompact_preimage (Submonoid.units_isCompact hCompact)⟩

end Coefficients

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- The given chart level and all the integral levels of Frobenius extensions
are open and compact in their stipulated point topologies. -/
theorem chartLevelTopology (σ : SecondKindInvolution E K A) (n : ℕ) :
    ChartLevelTopologyStatement.{u, v, w, uU} σ n := by
  intro hn p hp _ c θ C
  have : Module.Finite ℚ A := by
    let : Fintype (K →+* ℂ) := Fintype.ofFinite _
    have : Module.Finite (PadicAlgCl p) (PadicAlgCl p ⊗[ℚ] A) :=
      Module.Finite.of_surjective C.coordinates.symm.toLinearEquiv.toLinearMap
        C.coordinates.symm.surjective
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (PadicAlgCl p)
  constructor
  · let i := Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, hp.out⟩
    let : Algebra (Padic p) (BaseField p) := i.toAlgEquiv.toRingHom.toAlgebra
    let : IsScalarTower ℚ (Padic p) (BaseField p) :=
      IsScalarTower.of_algebraMap_eq fun q => (i.toAlgEquiv.commutes q).symm
    let : Module.Finite (Padic p) (BaseField p) :=
      Module.Finite.of_surjective (Algebra.linearMap (Padic p) (BaseField p)) i.surjective
    let : ContinuousSMul (Padic p) (BaseField p) := ⟨by
      simp only [Algebra.smul_def]
      exact (i.continuous.comp continuous_fst).mul continuous_snd⟩
    let e : BaseField p →ₐ[Padic p] PadicAlgCl p :=
      { (baseEmbedding p).toRingHom with
        commutes' := fun r => by
          change algebraMap (Padic p) (PadicAlgCl p) (i.toAlgEquiv.symm (i r)) = _
          exact congrArg (algebraMap (Padic p) (PadicAlgCl p))
            (i.toAlgEquiv.symm_apply_apply r) }
    have he : e.restrictScalars ℚ = baseEmbedding p := rfl
    have hLevel : integralLevel C (baseEmbedding p) = c.level := by
      have hOrder (x : BaseField p ⊗[ℚ] A) :
          x ∈ matrixOrder C (baseEmbedding p) ↔
            chartEquiv c.charts x ∈ integralMatrices K (rationalPrimePlace p) n := by
        change (∀ i k l, C.coordinates (AlgebraInvolution.changeCoefficients
          (baseEmbedding p) x) i k l ∈ geometricIntegers p) ↔
          ∀ w k l, chartEquiv c.charts x w k l ∈ w.1.adicCompletionIntegers K
        constructor
        · intro hx w k l
          obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w
          have hi := hx i k l
          rw [C.extendsChart x i] at hi
          exact (C.integers i _).mp hi
        · intro hx i k l
          rw [C.extendsChart x i]
          exact (C.integers i _).mpr (hx (harrisPlace p θ i) k l)
      ext g
      change (_ ∈ matrixOrder C (baseEmbedding p) ∧ _ ∈ matrixOrder C (baseEmbedding p)) ↔ _
      rw [hOrder, hOrder]
      rfl
    simpa only [he, hLevel] using integralLevel_isOpen_isCompact C hn e
  · intro r X
    let := X.localData.topology
    let := X.localData.valuativeRel
    let := X.localData.localField
    let := X.localData.moduleTopology
    exact integralLevel_isOpen_isCompact C hn X.embedding

end Langlands.Shimura.KottwitzLocal
