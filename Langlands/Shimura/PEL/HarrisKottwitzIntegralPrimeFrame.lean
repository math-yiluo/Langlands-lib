import Langlands.AbelianScheme.Tate.WeilPrimeScalarLattice
import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedAction
import Langlands.Shimura.PEL.HarrisKottwitzRegularPrimeTate
import Langlands.Shimura.PEL.HarrisKottwitzCompletedOrder
import Langlands.Shimura.PEL.RegularPadicLatticeIsometry
import Langlands.Shimura.PEL.HarrisKottwitzAssembleWeilFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFrameLattice

/-!
# A prime frame for an integral Harris tuple
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open KottwitzUnramified KottwitzUnramified.PadicCharts

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (X : HarrisKottwitzPrimeLocalTuple Dat P b) (u : PolarizationNumerator X)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (t : Spec (.of Ω) ⟶ S)

local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "T" => Over.mk t
local notation "W" => X.dualWitness
local notation "DX" => (W).dual P
local notation "V" => Tate.PrimeAdic.Rational X.abelian T p
local notation "i" => X.rationalAction
local notation "ρ" => leftPrimeTateAlgebraAction (p := p) X.abelian T i
local notation "τ" => (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
local notation "φ" => geometricPrimeWeilForm P W compatibility p t u.numerator
local notation "ψ" => D.harrisHodgePELFormBaseChange C ℚ_[p]
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp T p
local notation "μ₀" => Langlands.Rationalization.ofHom u.numerator

omit [IsCMField K] in
private theorem scalarWeilForm_adjoint_one (a : A) (x y : V) :
    φ (ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) x) y =
      φ x (ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] (τ) a) y) := by
  let := HarrisPolarizedWeilLevel.auxiliaryStarRing D C
  let compatible := IsInvolutionCompatible P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (W).hasDual ((W).additivity P W)
    (W).inverseBundle (W).evaluation (W).geometry (i).toRingHom
  have h : compatible μ₀ := (congrArg compatible u.rational_eq).mpr
    (IsInvolutionCompatible.smul P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability (W).hasDual ((W).additivity P W)
      (W).inverseBundle (W).evaluation (W).geometry X.rationalAction_involutionCompatible _)
  let dual₀ := dualHom0 P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability (W).hasDual (W).hasDual ((W).additivity P W)
    (W).inverseBundle (W).evaluation (W).inverseBundle (W).evaluation (W).geometry (W).geometry
  have hadj := h ((τ) a)
  change comp0 X.abelian X.abelian DX (i ((τ) a)).asHom μ₀ =
    comp0 X.abelian DX DX μ₀ (dual₀ (i ((τ) ((τ) a))).asHom) at hadj
  rw [AlgebraInvolution.apply_apply] at hadj
  have hpair := primeWeilAlongHom0_adjoint P W compatibility T p μ₀ (i a).asHom
    (i ((τ) a)).asHom hadj.symm x y
  rw [leftPrimeTateAlgebraAction_one_tmul, leftPrimeTateAlgebraAction_one_tmul]
  exact congrArg (TateTwist.primeTwistTrivialization p
    (TateTwist.geometricPrimeTwistTrivialization p Ω)).symm hpair

omit [IsCMField K] in
private theorem scalarWeilForm_adjoint (a : B) (x y : V) :
    φ (ρ a x) y = φ x (ρ ((τ).baseChange ℚ_[p] a) y) := by
  induction a using TensorProduct.inductionOn with
  | tmul c a =>
    have hc (z : A) : c ⊗ₜ[ℚ] z = c • ((1 : ℚ_[p]) ⊗ₜ[ℚ] z) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [AlgebraInvolution.baseChange_tmul, hc a, hc ((τ) a),
      map_smul (ρ), map_smul (ρ), LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul,
      scalarWeilForm_adjoint_one X u compatibility t]
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha']

omit [IsCMField K] [QuasiSeparatedSpace S] [IsAlgClosed Ω] [CharZero Ω] in
private theorem integralImage_stable (a : Dat.order) (z : V) (hz : z ∈ Λ) :
    ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] (a : A)) z ∈ Λ := by
  obtain ⟨x, rfl⟩ := hz
  rw [leftPrimeTateAlgebraAction_one_tmul, X.rationalAction_order a]
  obtain ⟨y, hy⟩ := Tate.PrimeAdic.homPToHom0_preserves_prime_image p T (X.action a).asHom x
  exact ⟨y, hy.symm⟩

private theorem scalarExtension_smul_mul (a : A ⊗[ℚ] ℚ_[p]) (x : B) :
    letI := scalarExtensionAlgebraModule A A ℚ_[p]
    a • x = (Algebra.TensorProduct.comm ℚ A ℚ_[p]) a * x := by
  let := scalarExtensionAlgebraModule A A ℚ_[p]
  induction a using TensorProduct.inductionOn with
  | tmul a c =>
    induction x using TensorProduct.inductionOn with
    | tmul d z =>
      rw [scalarExtensionAlgebraModule_tmul_smul A A ℚ_[p],
        Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rfl
    | add x y hx hy => rw [smul_add, mul_add, hx, hy]
  | add a a' ha ha' => rw [add_smul, map_add, add_mul, ha, ha']

local notation "Frame" => PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry (W).inverseBundle
    (W).evaluation compatibility T μ₀ A i A (D.harrisHodgePELForm C)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2400 in
/-- A geometric prime frame for the actual polarization numerator of an
integral tuple, carrying the reference lattice onto the integral Tate image. -/
def integralPrimeFrame (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (s : S ⟶ Spec (.of K)) :
    {f : Frame // primeFrameLattice D C p Dat X.abelian T i f.1 = Λ} := by
  have hn : 0 < n := Nat.zero_lt_one.trans D.rank_gt_one
  have hp : IsUnit (p : Γ(S, ⊤)) :=
    cmBaseTorsionUnit s ⟨p, (Fact.out : p.Prime).pos, trivial⟩
  have hiso : IsPrimeToPQuasiIsogeny p (homToHomP p u.numerator) := by
    rw [← u.numerator_eq, ← (PrimeLocalIntegers.isUnit_natCast p u.coprime).unit_spec]
    exact X.isPolarization.isPrimeToPQuasiIsogeny.unit_smul _
  obtain ⟨hAlt, hND, hDual⟩ := geometricPrimeWeilForm_properties P W compatibility
    p t u.numerator u.isPolarization hiso (cmBaseTorsionUnit s)
  let chart := Dat.completedOrderChart Kp.hyperspecial.2.choose.charts
  let f₀ := harrisRegularPrimeTateEquiv X.abelian i chart.charts ⟨0, hn⟩ X.dimension hp t
  let e : B ≃ₗ[ℚ_[p]] V := f₀.1
  let N := (Λ).map (e.symm.restrictScalars ℤ_[p]).toLinearMap
  have hN (z : B) : z ∈ N ↔ e z ∈ Λ :=
    ⟨fun ⟨y, hy, h⟩ => (e.symm_apply_eq.mp h) ▸ hy,
      fun hz => ⟨e z, hz, e.symm_apply_apply z⟩⟩
  have hΛ : Submodule.IsLattice ℚ_[p] Λ :=
    geometricPrimeTateImage_isLattice p t _ X.dimension hp
  letI : Submodule.IsLattice ℚ_[p] N := ⟨hΛ.fg.map _, by
    have hset : (N : Set B) = e.symm.toLinearMap '' (Λ : Set V) := rfl
    rw [hset, ← Submodule.map_span, hΛ.span_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.symm.surjective]⟩
  letI : Submodule.IsLattice ℚ_[p] Dat.lattice := ⟨Dat.lattice_fg, Dat.lattice_span⟩
  letI : FiniteDimensional K A := D.finite
  letI : FiniteDimensional ℚ A := Module.Finite.trans K A
  let φ' : LinearMap.BilinForm ℚ_[p] B := (φ).comp e.toLinearMap e.toLinearMap
  have hφ' (x y : B) : φ' x y = φ (e x) (e y) := rfl
  have hAlt' : φ'.IsAlt := fun x => (hφ' x x).trans (hAlt (e x))
  have hND' : φ'.Nondegenerate := by
    constructor
    · intro x hx
      apply e.map_eq_zero_iff.mp
      apply hND.1
      intro y
      obtain ⟨y, rfl⟩ := e.surjective y
      exact hx y
    · intro y hy
      apply e.map_eq_zero_iff.mp
      apply hND.2
      intro x
      obtain ⟨x, rfl⟩ := e.surjective x
      exact hy x
  have hDual' (x : B) :
      x ∈ N ↔ ∀ y ∈ N, φ' x y ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
    rw [hN, hDual]
    constructor
    · intro h y hy
      exact h (e y) ((hN y).mp hy)
    · intro h y hy
      obtain ⟨y, rfl⟩ := e.surjective y
      exact h y ((hN y).mpr hy)
  have hstable (a : A) (ha : a ∈ Dat.order) (x : B) (hx : x ∈ N) :
      ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * x ∈ N := by
    apply (hN _).mpr
    rw [show e (((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * x) =
      ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) (e x) from f₀.2 _ _]
    exact integralImage_stable X t ⟨a, ha⟩ _ ((hN x).mp hx)
  have hleft' : FormRespectsInvolution ((τ).baseChange ℚ_[p]) φ' := by
    intro a x y
    change φ' (a * x) y = φ' x (((τ).baseChange ℚ_[p] a) * y)
    calc
      _ = φ (ρ a (e x)) (e y) := congrArg (fun z => φ z (e y)) (f₀.2 a x)
      _ = φ (e x) (ρ ((τ).baseChange ℚ_[p] a) (e y)) :=
        scalarWeilForm_adjoint X u compatibility t a (e x) (e y)
      _ = _ := congrArg (φ (e x)) (f₀.2 _ _).symm
  let iso := regularPadicLatticeIsometry chart.charts D.toSecondKindInvolution hn Kp.hyperspecial.1
    ((τ).baseChange ℚ_[p]) Dat.lattice N
    (fun a ha x hx => Dat.mul_mem_of_completedOrderSpan Dat.lattice Dat.order_mul_mem_lattice
      ((chart.mem_iff a).mp ha) hx)
    (fun a ha x hx => Dat.mul_mem_of_completedOrderSpan N hstable ((chart.mem_iff a).mp ha) hx)
    ψ φ' (D.harrisHodgePELFormBaseChange_nondegenerate C ℚ_[p]) hND'
    (D.harrisHodgePELFormBaseChange_isAlt C ℚ_[p]) hAlt'
    (D.harrisHodgePELFormBaseChange_left C ℚ_[p]) hleft'
    (D.harrisHodgePELFormBaseChange_right C ℚ_[p]) Dat.lattice_selfDual hDual'
  let g := (iso.unit.mulRightLinearEquiv ℚ_[p]).trans e
  have hg (a x : B) : g (a * x) = ρ a (g x) := calc
    _ = e (a * (x * (iso.unit : B))) := congrArg e (mul_assoc a x _)
    _ = _ := f₀.2 a _
  letI := scalarExtensionAlgebraModule A A ℚ_[p]
  letI := primeTateAlgebraModule p A X.abelian T i
  let f : B ≃ₗ[A ⊗[ℚ] ℚ_[p]] V :=
    { g.toAddEquiv with
      map_smul' := fun a x => by
        rw [scalarExtension_smul_mul]
        change g ((Algebra.TensorProduct.comm ℚ A ℚ_[p]) a * x) =
          primeTateAlgebraAction p A X.abelian T i a (g x)
        rw [hg, leftPrimeTateAlgebraAction_swap] }
  refine ⟨⟨f, ?_⟩, ?_⟩
  · let tₚ := TateTwist.primeTwistTrivialization p
      (TateTwist.geometricPrimeTwistTrivialization p Ω)
    refine ⟨tₚ, fun x y => (tₚ).symm.injective ?_⟩
    exact (hφ' _ _).symm.trans ((iso.isometry x y).trans
      ((tₚ).symm_apply_apply (ψ x y)).symm)
  · apply SetLike.coe_injective
    rw [coe_primeFrameLattice]
    ext z
    obtain ⟨x, rfl⟩ := g.surjective z
    have hf (x : B) : f x = g x := rfl
    have hmem : g x ∈ Λ ↔ x ∈ Dat.lattice := (hN _).symm.trans (iso.mem_iff x)
    change (∃ y ∈ Dat.lattice, f y = g x) ↔ g x ∈ Λ
    constructor
    · rintro ⟨y, hy, h⟩
      have hxy : y = x := g.injective ((hf y).symm.trans h)
      exact hmem.mpr (hxy ▸ hy)
    · intro hx
      exact ⟨x, hmem.mp hx, hf x⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
