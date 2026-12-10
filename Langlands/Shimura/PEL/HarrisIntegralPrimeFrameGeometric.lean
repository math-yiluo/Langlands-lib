import Langlands.Shimura.PEL.HarrisKottwitzIntegralPrimeFrame
import Langlands.Shimura.PEL.HarrisRegularTateGeometric
import Langlands.AbelianScheme.Tate.WeilPrimeScalarLatticeGeometric

/-!
# Integral prime frames at geometric points of every characteristic
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    (P : Prerequisites.{0}) {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {Y : AbelianScheme S} (W : DualWitness Y) (i : A →ₐ[ℚ] End0 Y) (μ : Y ⟶ W.dual P)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S)

local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "T" => Over.mk t
local notation "DY" => W.dual P
local notation "V" => Tate.PrimeAdic.Rational Y T p
local notation "ρ" => leftPrimeTateAlgebraAction (p := p) Y T i
local notation "τ" => (D.harrisHodgePELAlgebra C).toSecondKindInvolution.rationalInvolution
local notation "φ[" h "]" => geometricPrimeWeilFormOfNeZero P W compatibility p t h μ
local notation "ψ" => D.harrisHodgePELFormBaseChange C ℚ_[p]
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage Y.toGrp T p
local notation "μ₀" => Langlands.Rationalization.ofHom μ
local notation "Compatible" => IsInvolutionCompatible P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual
  (W.additivity P W) W.inverseBundle W.evaluation W.geometry

omit [IsCMField K] [IsScalarTower ℚ K A] in
private theorem scalarWeilForm_adjoint_one (hpΩ : (p : Ω) ≠ 0)
    (hcompat : letI := auxiliaryStarRing D C
      Compatible i.toRingHom μ₀)
    (a : A) (x y : V) :
    φ[hpΩ] (ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) x) y =
      φ[hpΩ] x (ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] (τ) a) y) := by
  let := auxiliaryStarRing D C
  let dual₀ := dualHom0 P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability W.hasDual W.hasDual (W.additivity P W)
    W.inverseBundle W.evaluation W.inverseBundle W.evaluation W.geometry W.geometry
  have hadj := hcompat ((τ) a)
  change comp0 Y Y DY (i ((τ) a)).asHom μ₀ =
    comp0 Y DY DY μ₀ (dual₀ (i ((τ) ((τ) a))).asHom) at hadj
  rw [AlgebraInvolution.apply_apply] at hadj
  have hpair := primeWeilAlongHom0_adjoint P W compatibility T p μ₀ (i a).asHom
    (i ((τ) a)).asHom hadj.symm x y
  rw [leftPrimeTateAlgebraAction_one_tmul, leftPrimeTateAlgebraAction_one_tmul]
  exact congrArg (TateTwist.primeTwistTrivialization p
    (TateTwist.geometricPrimeTwistTrivializationOfNeZero p Ω hpΩ)).symm hpair

omit [IsCMField K] [IsScalarTower ℚ K A] in
private theorem scalarWeilForm_adjoint (hpΩ : (p : Ω) ≠ 0)
    (hcompat : letI := auxiliaryStarRing D C
      Compatible i.toRingHom μ₀)
    (a : B) (x y : V) :
    φ[hpΩ] (ρ a x) y = φ[hpΩ] x (ρ ((τ).baseChange ℚ_[p] a) y) := by
  induction a using TensorProduct.inductionOn with
  | tmul c a =>
    have hc (z : A) : c ⊗ₜ[ℚ] z = c • ((1 : ℚ_[p]) ⊗ₜ[ℚ] z) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [AlgebraInvolution.baseChange_tmul, hc a, hc ((τ) a),
      map_smul (ρ), map_smul (ρ), LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul,
      scalarWeilForm_adjoint_one P W i μ compatibility t hpΩ hcompat]
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha']

omit [IsCMField K] [QuasiSeparatedSpace S] [IsAlgClosed Ω] in
private theorem integralImage_stable (O : Set A)
    (horder : ∀ a ∈ O, ∃ f : EndP p Y, i a = endPToEnd0 p Y f)
    (a : A) (ha : a ∈ O) (z : V) (hz : z ∈ Λ) :
    ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) z ∈ Λ := by
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨f, hf⟩ := horder a ha
  rw [leftPrimeTateAlgebraAction_one_tmul, hf]
  obtain ⟨y, hy⟩ := Tate.PrimeAdic.homPToHom0_preserves_prime_image p T f.asHom x
  exact ⟨y, hy.symm⟩

omit [IsCMField K] in
/-- Stability under left multiplication by the elements `1 ⊗ a`, `a ∈ O`, extends to their
`ℤ_[p]`-span. -/
private theorem mul_mem_of_mem_span_tmul (O : Set A) (N : Submodule ℤ_[p] B)
    (hstable : ∀ a ∈ O, ∀ y ∈ N, ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * y ∈ N) {x y : B}
    (hx : x ∈ Submodule.span ℤ_[p] ((fun a : A => (1 : ℚ_[p]) ⊗ₜ[ℚ] a) '' O))
    (hy : y ∈ N) : x * y ∈ N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact hstable a ha y hy
  | zero => rw [zero_mul]; exact N.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact N.add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact N.smul_mem r ha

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
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
    W.evaluation compatibility T μ₀ A i A (D.harrisHodgePELForm C)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2400 in
/-- A geometric prime frame in given unramified matrix charts, at a geometric point of any
characteristic where `p` is invertible: for a full self-dual lattice `Λ₀` stable under the
integral matrix order of the charts, and a set `O ⊆ A` whose `ℤ_[p]`-span contains that order
and which acts through endomorphisms localized at `p`, a tensor-linear similitude whose
preimage of the integral prime Tate image is `Λ₀`. -/
def geometricChartPrimeFrame (charts : PlaceCharts K A (rationalPrimePlace p) n)
    (hunram : IsUnramifiedAt (rationalPrimePlace p) K)
    (Λ₀ : Submodule ℤ_[p] B) [Submodule.IsLattice ℚ_[p] Λ₀]
    (hΛ₀ : ∀ a : B, padicMatrixChart charts a ∈ integralMatrixOrder p K n →
      ∀ x ∈ Λ₀, a * x ∈ Λ₀)
    (hdual : ∀ x, x ∈ Λ₀ ↔ ∀ y ∈ Λ₀, ψ x y ∈ (algebraMap ℤ_[p] ℚ_[p]).range)
    (O : Set A)
    (hO : ∀ a : B, padicMatrixChart charts a ∈ integralMatrixOrder p K n →
      a ∈ Submodule.span ℤ_[p] ((fun a : A => (1 : ℚ_[p]) ⊗ₜ[ℚ] a) '' O))
    (hμ : W.IsPolarization P μ) (hiso : IsPrimeToPQuasiIsogeny p (homToHomP p μ))
    (hcompat : letI := auxiliaryStarRing D C
      Compatible i.toRingHom μ₀)
    (horder : ∀ a ∈ O, ∃ f : EndP p Y, i a = endPToEnd0 p Y f)
    (hdim : HarrisTaylor.PrescribedRelativeDimension E Y n)
    (hp : IsUnit (p : Γ(S, ⊤))) :
    {f : Frame // ∀ x : B, f.1 x ∈ Λ ↔ x ∈ Λ₀} := by
  have hn : 0 < n := Nat.zero_lt_one.trans D.rank_gt_one
  have hpΩ : (p : Ω) ≠ 0 := by
    have hunit : IsUnit (p : Γ(Spec (.of Ω), ⊤)) := by
      simpa only [map_natCast] using hp.map t.appTop.hom
    have h := hunit.map (Scheme.ΓSpecIso (.of Ω)).hom.hom
    simp only [map_natCast] at h
    exact h.ne_zero
  obtain ⟨hAlt, hND, hDual⟩ := geometricPrimeWeilFormOfNeZero_properties P W compatibility
    p t hpΩ μ hμ hiso
  let φ := geometricPrimeWeilFormOfNeZero P W compatibility p t hpΩ μ
  let f₀ := harrisRegularTateEquiv Y i charts ⟨0, hn⟩ hdim hp t
  let e : B ≃ₗ[ℚ_[p]] V := f₀.1
  let N := (Λ).map (e.symm.restrictScalars ℤ_[p]).toLinearMap
  have hN (z : B) : z ∈ N ↔ e z ∈ Λ :=
    ⟨fun ⟨y, hy, h⟩ => (e.symm_apply_eq.mp h) ▸ hy,
      fun hz => ⟨e z, hz, e.symm_apply_apply z⟩⟩
  have hΛ : Submodule.IsLattice ℚ_[p] Λ :=
    geometricPrimeTateImage_isLattice p t _ hdim hp
  letI : Submodule.IsLattice ℚ_[p] N := ⟨hΛ.fg.map _, by
    have hset : (N : Set B) = e.symm.toLinearMap '' (Λ : Set V) := rfl
    rw [hset, ← Submodule.map_span, hΛ.span_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.symm.surjective]⟩
  letI : FiniteDimensional K A := D.finite
  letI : FiniteDimensional ℚ A := Module.Finite.trans K A
  let φ' : LinearMap.BilinForm ℚ_[p] B := φ.comp e.toLinearMap e.toLinearMap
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
  have hstable (a : A) (ha : a ∈ O) (x : B) (hx : x ∈ N) :
      ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * x ∈ N := by
    apply (hN _).mpr
    rw [show e (((1 : ℚ_[p]) ⊗ₜ[ℚ] a) * x) =
      ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) (e x) from f₀.2 _ _]
    exact integralImage_stable i t O horder a ha _ ((hN x).mp hx)
  have hleft' : FormRespectsInvolution ((τ).baseChange ℚ_[p]) φ' := by
    intro a x y
    change φ' (a * x) y = φ' x (((τ).baseChange ℚ_[p] a) * y)
    calc
      _ = φ (ρ a (e x)) (e y) := congrArg (fun z => φ z (e y)) (f₀.2 a x)
      _ = φ (e x) (ρ ((τ).baseChange ℚ_[p] a) (e y)) :=
        scalarWeilForm_adjoint P W i μ compatibility t hpΩ hcompat a (e x) (e y)
      _ = _ := congrArg (φ (e x)) (f₀.2 _ _).symm
  let iso := regularPadicLatticeIsometry charts D.toSecondKindInvolution hn
    hunram ((τ).baseChange ℚ_[p]) Λ₀ N hΛ₀
    (fun a ha x hx => mul_mem_of_mem_span_tmul O N hstable (hO a ha) hx)
    ψ φ' (D.harrisHodgePELFormBaseChange_nondegenerate C ℚ_[p]) hND'
    (D.harrisHodgePELFormBaseChange_isAlt C ℚ_[p]) hAlt'
    (D.harrisHodgePELFormBaseChange_left C ℚ_[p]) hleft'
    (D.harrisHodgePELFormBaseChange_right C ℚ_[p]) hdual hDual'
  let g := (iso.unit.mulRightLinearEquiv ℚ_[p]).trans e
  have hg (a x : B) : g (a * x) = ρ a (g x) := calc
    _ = e (a * (x * (iso.unit : B))) := congrArg e (mul_assoc a x _)
    _ = _ := f₀.2 a _
  letI := scalarExtensionAlgebraModule A A ℚ_[p]
  letI := primeTateAlgebraModule p A Y T i
  let f : B ≃ₗ[A ⊗[ℚ] ℚ_[p]] V :=
    { g.toAddEquiv with
      map_smul' := fun a x => by
        rw [scalarExtension_smul_mul]
        change g ((Algebra.TensorProduct.comm ℚ A ℚ_[p]) a * x) =
          primeTateAlgebraAction p A Y T i a (g x)
        rw [hg, leftPrimeTateAlgebraAction_swap] }
  refine ⟨⟨f, ?_⟩, fun x => ?_⟩
  · let tₚ := TateTwist.primeTwistTrivialization p
      (TateTwist.geometricPrimeTwistTrivializationOfNeZero p Ω hpΩ)
    refine ⟨tₚ, fun x y => (tₚ).symm.injective ?_⟩
    exact (hφ' _ _).symm.trans ((iso.isometry x y).trans
      ((tₚ).symm_apply_apply (ψ x y)).symm)
  · change g x ∈ Λ ↔ x ∈ Λ₀
    exact (hN _).symm.trans (iso.mem_iff x)

/-- A geometric prime frame, at a geometric point of any characteristic where `p` is
invertible, for an abelian scheme with a Harris action, a polarization invertible at `p`
compatible with the involution, and the order of the datum acting through endomorphisms
localized at `p`: a tensor-linear similitude carrying the reference lattice onto the integral
prime Tate image. -/
def geometricIntegralPrimeFrame (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (hμ : W.IsPolarization P μ) (hiso : IsPrimeToPQuasiIsogeny p (homToHomP p μ))
    (hcompat : letI := auxiliaryStarRing D C
      Compatible i.toRingHom μ₀)
    (horder : ∀ a ∈ Dat.order, ∃ f : EndP p Y, i a = endPToEnd0 p Y f)
    (hdim : HarrisTaylor.PrescribedRelativeDimension E Y n)
    (hp : IsUnit (p : Γ(S, ⊤))) :
    {f : Frame // primeFrameLattice D C p Dat Y T i f.1 = Λ} := by
  letI : Submodule.IsLattice ℚ_[p] Dat.lattice := ⟨Dat.lattice_fg, Dat.lattice_span⟩
  let chart := Dat.completedOrderChart Kp.hyperspecial.2.choose.charts
  let f := geometricChartPrimeFrame P W i μ compatibility t chart.charts Kp.hyperspecial.1
    Dat.lattice
    (fun a ha x hx => Dat.mul_mem_of_completedOrderSpan Dat.lattice Dat.order_mul_mem_lattice
      ((chart.mem_iff a).mp ha) hx)
    Dat.lattice_selfDual (Dat.order : Set A) (fun a ha => (chart.mem_iff a).mp ha)
    hμ hiso hcompat horder hdim hp
  refine ⟨f.1, ?_⟩
  apply SetLike.coe_injective
  rw [coe_primeFrameLattice]
  ext z
  obtain ⟨x, rfl⟩ := f.1.1.surjective z
  change (∃ y ∈ Dat.lattice, f.1.1 y = f.1.1 x) ↔ f.1.1 x ∈ Λ
  rw [f.2 x]
  constructor
  · rintro ⟨y, hy, h⟩
    exact f.1.1.injective h ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Langlands.Shimura.PEL
