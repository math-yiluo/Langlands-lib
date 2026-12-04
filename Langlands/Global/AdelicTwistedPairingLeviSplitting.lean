import Langlands.Global.AdelicLeviTwistedPairingConvergence

/-! # The integrand of `I_Q` at translated points

The integrand of the `R`-term of Lapid's integral `I_Q(φ, ψ, τ̂_Q, T, ω)` (Lapid 2011, §5.2,
p.320) is `twistedPairingIntegrand`. The corresponding factor of the weighted full-Levi
integrand after removal of `β(y(m)) m^{-(x + x̄')}` is `leviPairingKernel`. This module records how the two
behave under left translation by a point `z` whose height is additive, `H_0(z g) = v + H_0(g)`,
when the truncated forms are eigenfunctions of `z`, and compares them at the points `z k`,
`k ∈ K`. These are the pointwise identities behind the factorization of `I_Q` through the Levi
integral (Lapid 2011, §7, p.324). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G

include hν in
/-- **The integrand of `I_Q` under a central translation.** Let `R ⊆ Q` be standard parabolic
subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `z, g ∈ G(𝔸)` and `v ∈ 𝔞_G` with `H_0(z g) = v + H_0(g)`,
and suppose `Λ^{T,R}φ(z g) = c₁ Λ^{T,R}φ(g)` and `Λ^{T,R}ψ(z g) = c₂ Λ^{T,R}ψ(g)`. Then the
integrand of the `R`-term of `I_Q` at `z g` is `c₁ c̄₂ e^{ω(v)}` times its value at `g`: the
projection to `𝔞_R` fixes `v`, and the cut-off functions `τ_R^Q`, `τ̂_Q` do not see `𝔞_G`. -/
theorem twistedPairingIntegrand_mul_of_height_add {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : (SQ : Set Roots) ⊆ Δ) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ)
    {z g : Points} {v : V T} (hv : v ∈ rootAnnihilator T Δ) {c₁ c₂ : ℂ}
    (hH : height hi hK hρ (z * g) = v + height hi hK hρ g)
    (h₁ : relativeTruncation hG hi D hK hρ SR Tp φ (z * g) =
      c₁ * relativeTruncation hG hi D hK hρ SR Tp φ g)
    (h₂ : relativeTruncation hG hi D hK hρ SR Tp ψ (z * g) =
      c₂ * relativeTruncation hG hi D hK hρ SR Tp ψ g) :
    twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ (z * g) =
      c₁ * (starRingEnd ℂ) c₂ * Complex.exp (ω v) *
        twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ g := by
  classical
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQ (hRQ hβ)
  have hvQ : v ∈ rootAnnihilator T (SQ : Set Roots) :=
    (mem_rootAnnihilator _ _).mpr fun α hα => (mem_rootAnnihilator _ _).mp hv α (hSQ hα)
  have hvR : v ∈ rootAnnihilator T (SR : Set Roots) :=
    (mem_rootAnnihilator _ _).mpr fun α hα => (mem_rootAnnihilator _ _).mp hv α (hSRΔ hα)
  have hπ : ∀ H : V T, ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (v + H) =
      v + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) H := fun H => by
    rw [map_add, ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hvR]
  have hτ : ∀ H : V T,
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (v + H - Tp) =
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (H - Tp) := fun H => by
    rw [ArthurRelative.tau_eq hG hi D _ hSQ, ArthurRelative.tau_eq hG hi D _ hSQ]
    refine if_congr (forall₂_congr fun β hβ => ?_) rfl rfl
    rw [show v + H - Tp = v + (H - Tp) by abel, map_add,
      ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hvR, map_add,
      (mem_rootAnnihilator _ _).mp hvQ β hβ.1, zero_add]
  have hτh : ∀ H : V T, ArthurRelative.tauHat hG hi ν D (SQ : Set Roots) Δ (v + H - Tp) =
      ArthurRelative.tauHat hG hi ν D (SQ : Set Roots) Δ (H - Tp) := fun H => by
    rw [show v + H - Tp = v + (H - Tp) by abel]
    exact tauHat_add_of_mem_rootAnnihilator hG hi D (subset_refl _) hv _
  unfold twistedPairingIntegrand
  rw [hH, h₁, h₂, hπ, hτ, hτh, map_add, Complex.exp_add, map_mul]
  ring

/-- **The integrand of `I_Q` at `z k`.** For `z ∈ G(𝔸)` and `k ∈ K`, the integrand of the
`R`-term of `I_Q` at `z k` is the kernel of the Levi pairing at `(z, k)` times
`e^{ω(H_Q(z))} τ̂_Q(H_0(z) − T)`: the height of `z k` is the height of `z`. -/
theorem twistedPairingIntegrand_mul_compact (SR SQ : Finset Roots) (Tp : V T)
    (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ) (z : Points) {k : Points} (hk : k ∈ K) :
    twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ (z * k) =
      leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ z k *
        Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ z))) *
        (ArthurRelative.tauHat hG hi ν D (SQ : Set Roots) Δ (height hi hK hρ z - Tp) : ℂ) := by
  have hH : height hi hK hρ (z * k) = height hi hK hρ z := by
    simp only [height, hK.height_mul_right z hk]
  unfold twistedPairingIntegrand leviPairingKernel
  rw [hH]
  generalize height hi hK hρ z = H
  have he : Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) H)) =
      Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) H -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H)) *
      Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H)) := by
    rw [← Complex.exp_add, ← map_add, sub_add_cancel]
  rw [he]
  ring

include hν in
/-- **The kernel of the Levi pairing under a translation by a point of `A_Q`.** Let
`z₀, z, g ∈ G(𝔸)` and `v ∈ 𝔞_Q` with `H_0(z₀ z) = v + H_0(z)`, and suppose
`Λ^{T,R}φ(z₀ z g) = c₁ Λ^{T,R}φ(z g)` and `Λ^{T,R}ψ(z₀ z g) = c₂ Λ^{T,R}ψ(z g)`. Then the kernel
of the Levi pairing at `(z₀ z, g)` is `c₁ c̄₂` times the kernel at `(z, g)`: `H_R − H_Q` and
`τ_R^Q` do not see `𝔞_Q`. -/
theorem leviPairingKernel_mul_of_height_add {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : (SQ : Set Roots) ⊆ Δ) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ)
    {z₀ z g : Points} {v : V T} (hv : v ∈ rootAnnihilator T (SQ : Set Roots)) {c₁ c₂ : ℂ}
    (hH : height hi hK hρ (z₀ * z) = v + height hi hK hρ z)
    (h₁ : relativeTruncation hG hi D hK hρ SR Tp φ (z₀ * z * g) =
      c₁ * relativeTruncation hG hi D hK hρ SR Tp φ (z * g))
    (h₂ : relativeTruncation hG hi D hK hρ SR Tp ψ (z₀ * z * g) =
      c₂ * relativeTruncation hG hi D hK hρ SR Tp ψ (z * g)) :
    leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (z₀ * z) g =
      c₁ * (starRingEnd ℂ) c₂ * leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ z g := by
  classical
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQ (hRQ hβ)
  have hvR : v ∈ rootAnnihilator T (SR : Set Roots) :=
    (mem_rootAnnihilator _ _).mpr fun α hα => (mem_rootAnnihilator _ _).mp hv α (hRQ hα)
  have hπR : ∀ H : V T, ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (v + H) =
      v + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) H := fun H => by
    rw [map_add, ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hvR]
  have hπQ : ∀ H : V T, ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (v + H) =
      v + ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H := fun H => by
    rw [map_add, ArthurRelative.levelProjection_eq_self hG hi D hν hSQ hv]
  have hτ : ∀ H : V T,
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (v + H - Tp) =
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (H - Tp) := fun H => by
    rw [ArthurRelative.tau_eq hG hi D _ hSQ, ArthurRelative.tau_eq hG hi D _ hSQ]
    refine if_congr (forall₂_congr fun β hβ => ?_) rfl rfl
    rw [show v + H - Tp = v + (H - Tp) by abel, map_add,
      ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hvR, map_add,
      (mem_rootAnnihilator _ _).mp hv β hβ.1, zero_add]
  unfold leviPairingKernel
  rw [hH, h₁, h₂, hπR, hπQ, hτ, add_sub_add_left_eq_sub, map_mul]
  ring

end Langlands.Global.ArthurTruncation
