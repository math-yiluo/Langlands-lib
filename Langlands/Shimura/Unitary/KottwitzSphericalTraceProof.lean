import Langlands.Shimura.Unitary.KottwitzSphericalTraceParameter

/-! # The trace of the right-frame spherical test function -/

noncomputable section

set_option autoImplicit false

universe u v w uU uL uV uΩ

namespace Langlands.Shimura.KottwitzLocal

open Langlands.Cohomology.Weights LevelHecke KottwitzUnramified KottwitzDual

private theorem rootPowerSum_map {F M : Type*} [Field F] [Field M]
    {P : Polynomial F} (hP : P.Splits) (ι : F →+* M) (j : ℕ) :
    rootPowerSum (P.map ι) j = ι (rootPowerSum P j) := by
  rw [rootPowerSum, hP.roots_map ι, Multiset.map_map, rootPowerSum, map_multiset_sum,
    Multiset.map_map]
  simp only [Function.comp_apply, map_pow]

private theorem trace_identity_of_algClosure {L M : Type*} [Field L] [Field M]
    {P : Polynomial L} {a : L} {j : ℕ}
    (h : algebraMap L (AlgebraicClosure L) a =
      rootPowerSum (P.map (algebraMap L (AlgebraicClosure L))) j)
    (ι : L →+* M) (hs : (P.map ι).Splits) :
    ι a = rootPowerSum (P.map ι) j := by
  let η : M →+* AlgebraicClosure M := algebraMap M (AlgebraicClosure M)
  let : Algebra L (AlgebraicClosure M) := (η.comp ι).toAlgebra
  let φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure M := IsAlgClosed.lift
  have hφ : φ.toRingHom.comp (algebraMap L (AlgebraicClosure L)) = η.comp ι :=
    RingHom.ext φ.commutes
  apply η.injective
  calc
    η (ι a) = φ (algebraMap L (AlgebraicClosure L) a) :=
      (RingHom.congr_fun hφ a).symm
    _ = φ (rootPowerSum (P.map (algebraMap L (AlgebraicClosure L))) j) := congrArg φ h
    _ = rootPowerSum ((P.map (algebraMap L (AlgebraicClosure L))).map φ.toRingHom) j :=
      (rootPowerSum_map (IsAlgClosed.splits _) φ.toRingHom j).symm
    _ = η (rootPowerSum (P.map ι) j) := by
      rw [Polynomial.map_map, hφ, ← Polynomial.map_map, rootPowerSum_map hs]

section MinusculeSatake

open NumberField
open scoped Classical

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

variable (hΦ) in
/-- The actual spherical trace of the ordinary base-change image is the
power sum of the right-frame Frobenius polynomial over each coefficient
realization in which it splits. -/
theorem sphericalTraceIdentity (B : SphericalBaseChange hΦ D)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n) :
    SphericalTraceIdentity.{u, v, w, uU, uL, uV, uΩ} hΦ B hconj := by
  intro hunr _hj L _ _ π hπ s P hP
  obtain ⟨ξ, t, hξ, ht, hpoly⟩ := hP
  let Ω := AlgebraicClosure L
  let : CharZero Ω := Algebra.charZero_of_charZero L Ω
  have htr : algebraMap L Ω (sphericalHeckeTrace π.representation B.fj) =
      rootPowerSum (P.map (algebraMap L Ω)) j := by
    rw [hpoly]
    exact sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf hΦ B hconj hunr π hπ ξ hξ s t ht
  dsimp only
  constructor
  · intro M _ _ hs
    exact trace_identity_of_algClosure htr (algebraMap L M) hs
  · intro ι
    exact trace_identity_of_algClosure htr ι (IsAlgClosed.splits _)

end MinusculeSatake

end Langlands.Shimura.KottwitzLocal
