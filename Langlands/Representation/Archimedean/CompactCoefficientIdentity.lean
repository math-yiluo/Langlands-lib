import Langlands.Representation.Archimedean.AlternatingCornerIdentity
import Langlands.Representation.Archimedean.CompactAverageKernels

/-! # Transferring compact integral identities through matrix coefficients -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open CompactAverageKernel

universe u uG uV uE

section CoefficientSum

variable {G : Type uG} [Monoid G] [TopologicalSpace G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private theorem sum_functional_coefficient {J : Type*} [Fintype J] {S : Set G} [CompactSpace S]
    (A : J → CompactAverageKernel.{u} G) (c : J → ℂ)
    (hsub : ∀ j, Set.range (A j).path ⊆ S)
    (τ : G →* (H →L[ℂ] H)) (hτ : Continuous fun z : G × H => τ z.1 z.2)
    (x : H) (l : H →L[ℂ] ℂ) :
    (∑ j, c j • (A j).functional (hsub j)) (coefficient τ hτ S x l) =
      l ((∑ j, c j • (A j).action τ hτ) x) := by
  simp only [sum_apply, smul_apply, functional_coefficient, map_sum, map_smul]

end CoefficientSum

section Tests

variable {G : Type uG} [Monoid G] [TopologicalSpace G]
  {ι : Type*} {V : ι → Type uV}
  [∀ d, NormedAddCommGroup (V d)] [∀ d, NormedSpace ℂ (V d)] [∀ d, CompleteSpace (V d)]
  (σ : ∀ d, G →* (V d →L[ℂ] V d)) (hσ : ∀ d, Continuous fun z : G × V d => σ d z.1 z.2)

/-- The coefficients detect continuous linear functionals on each compact subset of the group. -/
def CompactCoefficientDetection : Prop :=
  ∀ (S : Set G), IsCompact S → ∀ (L : C(S, ℂ) →ₗ[ℂ] ℂ), Continuous L →
    (∀ d (z : V d) (l : V d →L[ℂ] ℂ), L (coefficient (σ d) (hσ d) S z l) = 0) → L = 0

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun z : G × E => ρ z.1 z.2)

/-- A finite linear combination of compact averages vanishes on every continuous
Hilbert action if it vanishes on a family whose coefficients detect functionals. -/
theorem sum_compactActions_eq_zero_of_tests {J : Type*} [Fintype J]
    (hdetect : CompactCoefficientDetection σ hσ)
    (A : J → CompactAverageKernel.{u} G) (c : J → ℂ)
    (htest : ∀ d, ∑ j, c j • (A j).action (σ d) (hσ d) = 0) :
    ∑ j, c j • (A j).action ρ hρ = 0 := by
  let S := ⋃ j, Set.range (A j).path
  have hS : IsCompact S := isCompact_iUnion (fun j => isCompact_range (A j).path.continuous)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hsub (j : J) : Set.range (A j).path ⊆ S := fun _ hx => Set.mem_iUnion.mpr ⟨j, hx⟩
  let L : C(S, ℂ) →L[ℂ] ℂ := ∑ j, c j • (A j).functional (hsub j)
  have hLlin : L.toLinearMap = 0 := hdetect S hS L.toLinearMap L.continuous fun d x l => by
    change (∑ j, c j • (A j).functional (hsub j)) (coefficient (σ d) (hσ d) S x l) = 0
    rw [sum_functional_coefficient A c hsub (σ d) (hσ d) x l, htest, zero_apply, map_zero]
  have hL : L = 0 := by
    ext f
    exact LinearMap.congr_fun hLlin f
  ext x
  apply ext_inner_left ℂ
  intro y
  change innerSL ℂ y ((∑ j, c j • (A j).action ρ hρ) x) = innerSL ℂ y 0
  have he : L (coefficient ρ hρ S x (innerSL ℂ y)) = _ :=
    sum_functional_coefficient A c hsub ρ hρ x (innerSL ℂ y)
  rw [← he, hL, zero_apply, map_zero]

end Tests

section Corner

variable {G : Type uG} [Monoid G] [TopologicalSpace G] [ContinuousMul G]

private def cornerKernel (P Q : CompactAverageKernel.{u} G) (g : G) :
    CompactAverageKernel.{u} G := (P.mul (point g)).mul Q

private def cornerWord {r : ℕ} (P Q : CompactAverageKernel.{u} G)
    (a b : Fin r → G) (π : Equiv.Perm (Fin r)) : CompactAverageKernel.{u} G :=
  (List.ofFn fun i => (cornerKernel P Q (a (π i))).mul (cornerKernel P Q (b i))).foldr
    mul (point (1 : G))

private theorem sum_action_cornerWord {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (τ : G →* (H →L[ℂ] H)) (hτ : Continuous fun z : G × H => τ z.1 z.2)
    {r : ℕ} (P Q : CompactAverageKernel.{u} G) (a b : Fin r → G) :
    let A := P.action τ hτ
    let B := Q.action τ hτ
    ∑ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : ℂ) •
        (cornerWord P Q a b π).action τ hτ =
      interleavedAlternation (fun i => A * τ (b i) * B) (fun i => A * τ (a i) * B) := by
  simp only [cornerWord, cornerKernel, action_foldr, List.map_ofFn, Function.comp_def, action_mul,
    action_point, interleavedAlternation_apply, Units.smul_def, Int.cast_smul_eq_zsmul]

variable {ι : Type*} {V : ι → Type uV}
  [∀ d, NormedAddCommGroup (V d)] [∀ d, NormedSpace ℂ (V d)] [∀ d, CompleteSpace (V d)]
  (σ : ∀ d, G →* (V d →L[ℂ] V d)) (hσ : ∀ d, Continuous fun z : G × V d => σ d z.1 z.2)
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun z : G × E => ρ z.1 z.2)

/-- A compact corner identity transfers through the coefficients of a detecting family. -/
theorem interleavedAlternation_compactKernel_corner_eq_zero_of_tests
    {r : ℕ} (hdetect : CompactCoefficientDetection σ hσ)
    (P Q : CompactAverageKernel.{u} G) (a b : Fin r → G)
    (htest : ∀ d,
      let τ := σ d
      let A := P.action τ (hσ d)
      let B := Q.action τ (hσ d)
      interleavedAlternation (fun i => A * τ (b i) * B) (fun i => A * τ (a i) * B) = 0) :
    let A := P.action ρ hρ
    let B := Q.action ρ hρ
    interleavedAlternation (fun i => A * ρ (b i) * B) (fun i => A * ρ (a i) * B) = 0 := by
  let c (π : Equiv.Perm (Fin r)) : ℂ := (Equiv.Perm.sign π : ℤ)
  have h := sum_compactActions_eq_zero_of_tests σ hσ ρ hρ hdetect (cornerWord P Q a b) c
    (fun d => (sum_action_cornerWord (σ d) (hσ d) P Q a b).trans (htest d))
  exact (sum_action_cornerWord ρ hρ P Q a b).symm.trans h

end Corner

end Langlands.Archimedean
