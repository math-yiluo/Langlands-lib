import Langlands.Algebra.PadicLatticeAlmostAll
import Langlands.Shimura.PEL.HarrisIntegralPrimeFrameGeometric
import Langlands.Shimura.PEL.HarrisIntegralPairing
import Langlands.Shimura.Unitary.HarrisClozelDivisionChartLevels

/-!
# Integral prime frames at almost all auxiliary primes for the global Harris lattice
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzUnramified

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum PadicCharts

variable {E K A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {ι : Type*} (b : Module.Basis ι ℚ A) {n : ℕ} {σ : SecondKindInvolution E K A}

/-- The `ℚ`-algebra structure of the completions of `ℚ` used by the charts. -/
local instance (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

/-- The identification of `ℚ_[q]` with the completion of `ℚ` at a prime `q` matches `ℤ_[q]` with
the completed integers. -/
private theorem adicCompletionEquiv_mem_adicCompletionIntegers_iff_primes (q : Nat.Primes)
    (z : ℚ_[q]) :
    Padic.adicCompletionEquiv (𝓞 ℚ) q z ∈
        adicCompletionIntegers ℚ ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) ↔
      z ∈ (algebraMap ℤ_[q] ℚ_[q]).range := by
  constructor
  · intro h
    refine ⟨(PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q).symm ⟨_, h⟩, ?_⟩
    change (((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q).symm ⟨_, h⟩ : ℤ_[q]) : ℚ_[q]) = z
    rw [PadicInt.coe_adicCompletionIntegersEquiv_symm_apply]
    exact (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm_apply_apply z
  · rintro ⟨w, rfl⟩
    have h := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q w).2
    rw [PadicInt.coe_adicCompletionIntegersEquiv_apply] at h
    exact h

/-- The identification of `ℚ_[ℓ]` with the completion of `ℚ` at `ℓ` matches `ℤ_[ℓ]` with the
completed integers. -/
theorem adicCompletionEquiv_mem_adicCompletionIntegers_iff (ℓ : ℕ) [Fact ℓ.Prime] (z : ℚ_[ℓ]) :
    Padic.adicCompletionEquiv (𝓞 ℚ) (⟨ℓ, Fact.out⟩ : Nat.Primes) z ∈
        adicCompletionIntegers ℚ (rationalPrimePlace ℓ) ↔
      z ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range :=
  adicCompletionEquiv_mem_adicCompletionIntegers_iff_primes ⟨ℓ, Fact.out⟩ z

/-- For a chart integral in a rational basis `b`, an element of `ℚ_[ℓ] ⊗ A` has integral
matrix coordinates exactly when its `b`-coordinates lie in `ℤ_[ℓ]`. -/
theorem padicMatrixChart_mem_integralMatrixOrder_iff (ℓ : ℕ) [Fact ℓ.Prime]
    {c : UnramifiedChart σ (rationalPrimePlace ℓ) n} (hc : c.isIntegralIn b)
    (y : ℚ_[ℓ] ⊗[ℚ] A) :
    padicMatrixChart c.charts y ∈ integralMatrixOrder ℓ K n ↔
      ∀ i, (b.baseChange ℚ_[ℓ]).repr y i ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range := by
  let f : ℚ_[ℓ] →ₐ[ℚ] (rationalPrimePlace ℓ).adicCompletion ℚ :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨ℓ, Fact.out⟩ : Nat.Primes)).toAlgEquiv.toAlgHom
  have hy : padicMatrixChart c.charts y =
      chartEquiv c.charts (AlgebraInvolution.changeCoefficients (A := A) f y) := rfl
  rw [hy]
  refine ((mem_integralMatrixOrder _).trans (hc _)).trans (forall_congr' fun i => ?_)
  have h : (b.baseChange ((rationalPrimePlace ℓ).adicCompletion ℚ)).repr
      (AlgebraInvolution.changeCoefficients (A := A) f y) i =
        f ((b.baseChange ℚ_[ℓ]).repr y i) :=
    repr_changeCoefficients b f y i
  exact (Eq.to_iff (congrArg (· ∈ adicCompletionIntegers ℚ (rationalPrimePlace ℓ)) h)).trans
    (adicCompletionEquiv_mem_adicCompletionIntegers_iff ℓ _)

end Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.PEL

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Algebra.PadicLattice
open HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

section Algebra

variable {A : Type*} [Ring A] [Algebra ℚ A] (p : ℕ) [Fact p.Prime]

local notation "ι" => TensorProduct.mk ℚ ℚ_[p] A 1

/-- If `O` carries `L` into itself by left multiplication, then the `ℤ_[p]`-span of `O`
carries the `ℤ_[p]`-span of `L` into itself. -/
theorem mul_mem_padicSpan (O L : Submodule ℤ A) (hOL : ∀ a ∈ O, ∀ x ∈ L, a * x ∈ L)
    {a x : ℚ_[p] ⊗[ℚ] A} (ha : a ∈ padicSpan p ι O) (hx : x ∈ padicSpan p ι L) :
    a * x ∈ padicSpan p ι L := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨o, ho, rfl⟩ := ha
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine Submodule.subset_span ⟨o * y, hOL o ho y hy, ?_⟩
      change (1 : ℚ_[p]) ⊗ₜ[ℚ] (o * y) = ((1 : ℚ_[p]) ⊗ₜ[ℚ] o) * ((1 : ℚ_[p]) ⊗ₜ[ℚ] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

end Algebra

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {p : ℕ} [Fact p.Prime]

local notation "ι[" ℓ "]" => TensorProduct.mk ℚ ℚ_[ℓ] A 1
local notation "Lat" => D.harrisHodgePELIntegralLattice C
local notation "Ord" => (D.harrisHodgePELIntegralOrder C).toSubmodule

omit [IsCMField K] in
/-- The local conditions at a prime `ℓ` under which the global Harris lattice gives integral
frames at `ℓ`: the CM field is unramified at `ℓ`; in some place charts at `ℓ`, every element
with integral matrix coordinates lies in the `ℤ_[ℓ]`-span of the global integral order; and the
`ℤ_[ℓ]`-span of the global integral lattice is self-dual for the Harris PEL form. -/
def IsAuxiliaryFramePrime (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  IsUnramifiedAt (rationalPrimePlace ℓ) K ∧
    ∃ charts : PlaceCharts K A (rationalPrimePlace ℓ) n,
      (∀ a : ℚ_[ℓ] ⊗[ℚ] A, padicMatrixChart charts a ∈ integralMatrixOrder ℓ K n →
        a ∈ padicSpan ℓ ι[ℓ] Ord) ∧
      ∀ x : ℚ_[ℓ] ⊗[ℚ] A, x ∈ padicSpan ℓ ι[ℓ] Lat ↔ ∀ y ∈ padicSpan ℓ ι[ℓ] Lat,
        D.harrisHodgePELFormBaseChange C ℚ_[ℓ] x y ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range

omit [IsCMField K] in
/-- **Auxiliary frame primes are cofinite.** Every prime outside a finite set satisfies the
local conditions of `IsAuxiliaryFramePrime`. -/
theorem exists_finset_isAuxiliaryFramePrime :
    ∃ T : Finset ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ T → IsAuxiliaryFramePrime D C ℓ := by
  classical
  have : FiniteDimensional K A := D.finite
  have : FiniteDimensional ℚ A := Module.Finite.trans K A
  -- instances required by the statement's section context; the statement does not use them
  let : Algebra E (Global.Adeles K) :=
    ((algebraMap K (Global.Adeles K)).comp (algebraMap E K)).toAlgebra
  have : IsScalarTower E K (Global.Adeles K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra ℚ (Global.Adeles E) :=
    ((algebraMap E (Global.Adeles E)).comp (algebraMap ℚ E)).toAlgebra
  obtain ⟨S₁, hS₁⟩ := HarrisClozel.exists_finset_integralUnramifiedChart D
  let b₀ := (integralBasis K).smulTower (Module.finBasis K A)
  let Lb : Submodule ℤ A := Submodule.span ℤ (Set.range b₀)
  have hint : ∀ x ∈ Lat, ∀ y ∈ Lat,
      D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range := fun x hx y hy =>
    D.harrisHodgePELIntegralLattice_isInteger C ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨d₁, hd₁, h₁⟩ := exists_nsmul_le_of_fg Ord (M := Lb)
    (Submodule.fg_span (Set.finite_range b₀))
  obtain ⟨d₂, hd₂, h₂⟩ := exists_padicSpan_selfDual (D.harrisHodgePELForm C)
    (D.harrisHodgePELForm_nondegenerate C) Lat hint
  refine ⟨S₁ ∪ Finset.range (d₁ + d₂ + 1), fun ℓ _ hℓ => ?_⟩
  rw [Finset.mem_union, not_or, Finset.mem_range, not_lt] at hℓ
  have hndvd {d : ℕ} (hd : 0 < d) (hle : d ≤ d₁ + d₂) : ¬ ℓ ∣ d := fun h => by
    have := Nat.le_of_dvd hd h
    omega
  obtain ⟨hunram, c, hc⟩ := hS₁ ℓ hℓ.1
  refine ⟨hunram, c.charts, fun a ha => ?_, h₂ ℓ (hndvd hd₂ (by omega))⟩
  apply padicSpan_le_of_nsmul_le ℓ _ d₁ (hndvd hd₁ (by omega)) h₁
  have hmem : a ∈ Submodule.span ℤ_[ℓ] (Set.range (b₀.baseChange ℚ_[ℓ])) := by
    rw [Module.Basis.mem_span_iff_repr_mem]
    exact (padicMatrixChart_mem_integralMatrixOrder_iff b₀ ℓ hc a).mp ha
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨k, rfl⟩
  exact ⟨b₀ k, Submodule.subset_span ⟨k, rfl⟩, by
    rw [Module.Basis.baseChange_apply]
    rfl⟩

variable (P : Prerequisites.{0}) {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {Y : AbelianScheme S} (W : DualWitness Y) (i : A →ₐ[ℚ] End0 Y) (μ : Y ⟶ W.dual P)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S)

local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "T" => Over.mk t
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage Y.toGrp T p
local notation "μ₀" => Langlands.Rationalization.ofHom μ
local notation "Compatible" => IsInvolutionCompatible P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual
  (W.additivity P W) W.inverseBundle W.evaluation W.geometry
local notation "Frame" => PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
    W.evaluation compatibility T μ₀ A i A (D.harrisHodgePELForm C)

/-- An integral prime frame at an auxiliary prime `p` satisfying `IsAuxiliaryFramePrime`, at a
geometric point of any characteristic where `p` is invertible, for an abelian scheme with a
Harris action, a polarization invertible at `p` compatible with the involution, and the global
integral order acting through endomorphisms localized at `p`: a tensor-linear similitude whose
preimage of the integral prime Tate image is the `ℤ_[p]`-span of the global integral lattice. -/
def auxiliaryPrimeFrame (hgood : IsAuxiliaryFramePrime D C p)
    (hμ : W.IsPolarization P μ) (hiso : IsPrimeToPQuasiIsogeny p (homToHomP p μ))
    (hcompat : letI := auxiliaryStarRing D C
      Compatible i.toRingHom μ₀)
    (horder : ∀ a ∈ D.harrisHodgePELIntegralOrder C, ∃ f : EndP p Y, i a = endPToEnd0 p Y f)
    (hdim : HarrisTaylor.PrescribedRelativeDimension E Y n)
    (hp : IsUnit (p : Γ(S, ⊤))) :
    {f : Frame // ∀ x : B, f.1 x ∈ Λ ↔ x ∈ padicSpan p ι[p] Lat} :=
  letI : FiniteDimensional K A := D.finite
  letI : FiniteDimensional ℚ A := Module.Finite.trans K A
  letI : Submodule.IsLattice ℚ_[p] (padicSpan p ι[p] Lat) :=
    padicSpan_isLattice p ι[p] Lat (span_range_tensorMk p)
  geometricChartPrimeFrame P W i μ compatibility t hgood.2.choose hgood.1 (padicSpan p ι[p] Lat)
    (fun _ ha _ hx => mul_mem_padicSpan p Ord Lat
      (fun _ ho _ hy => D.harrisHodgePELIntegralOrder_mul_mem_integralLattice C ho hy)
      (hgood.2.choose_spec.1 _ ha) hx)
    hgood.2.choose_spec.2 (D.harrisHodgePELIntegralOrder C : Set A) hgood.2.choose_spec.1
    hμ hiso hcompat horder hdim hp

end Langlands.Shimura.PEL
