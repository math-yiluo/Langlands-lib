import Langlands.Representation.RealReductive.TwistedIntertwinerScalarStatement
import Langlands.Representation.Archimedean.UnitaryCommutant

/-!
# Intertwiners with the twist by an involution: proof

Proof of `Langlands.RealReductive.TwistedIntertwinerScalarStatement n` for every `n`
(`twistedIntertwinerScalar`). The only analytic input is Schur's lemma for a topologically
irreducible unitary representation on a Hilbert space,
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute` (Wallach 1988, 1.2.1). The kernel
of a nonzero intertwiner is a closed invariant subspace, so it is zero; the composite of two
intertwiners commutes with the representation because `θ² = 1`, so it is a scalar. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false

variable {n : ℕ}

/-- The automorphism `θ(g) = σ(g)⁻¹` of `GL_n(ℂ)` is an involution. -/
theorem inverseUnits_inverseUnits (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (g : ComplexGroup n) : σ.inverseUnits (σ.inverseUnits g) = g :=
  σ.inverseUnits.left_inv g

/-- The composite `B ∘ C` of two intertwiners of `P` with `P ∘ θ` commutes with every `P(g)`,
because `θ(θ g) = g`. -/
theorem comp_commute_of_twistedIntertwiners (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (P : ComplexGroupRepresentation n) {B C : P.Space →L[ℂ] P.Space}
    (hB : ∀ g : ComplexGroup n, B ∘L P.action g = P.action (σ.inverseUnits g) ∘L B)
    (hC : ∀ g : ComplexGroup n, C ∘L P.action g = P.action (σ.inverseUnits g) ∘L C)
    (g : ComplexGroup n) : Commute (B ∘L C) (P.action g) := by
  change (B ∘L C) ∘L P.action g = P.action g ∘L (B ∘L C)
  rw [ContinuousLinearMap.comp_assoc, hC, ← ContinuousLinearMap.comp_assoc, hB,
    inverseUnits_inverseUnits, ContinuousLinearMap.comp_assoc]

/-- A nonzero intertwiner of `P` with `P ∘ θ` is injective: its kernel is a closed subspace
invariant under `P`, and it is not the whole space. -/
theorem injective_of_twistedIntertwiner (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (P : ComplexGroupRepresentation n) {A : P.Space →L[ℂ] P.Space} (hA0 : A ≠ 0)
    (hA : ∀ g : ComplexGroup n, A ∘L P.action g = P.action (σ.inverseUnits g) ∘L A)
    (x : P.Space) (hx : A x = 0) : x = 0 := by
  have hinv : ∀ g : ComplexGroup n, ∀ w ∈ A.ker, P.action g w ∈ A.ker := by
    intro g w hw
    change A w = 0 at hw
    change A (P.action g w) = 0
    have h := congrArg (fun T : P.Space →L[ℂ] P.Space => T w) (hA g)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, hw, map_zero]
  rcases P.irreducible.2 A.ker A.isClosed_ker hinv with hbot | htop
  · have hx' : x ∈ A.ker := hx
    rw [hbot] at hx'
    exact (Submodule.mem_bot ℂ).mp hx'
  · exfalso
    apply hA0
    ext v
    have hv : v ∈ A.ker := by rw [htop]; exact Submodule.mem_top
    exact hv

/-- **Intertwiners with the twist by an involution** (Wallach 1988, 1.2.1, printed
pp. 20–21; Clozel 1991, printed p. 110). For every `n`, `TwistedIntertwinerScalarStatement n`
holds: a nonzero intertwiner `A` of `P` with `P ∘ θ` has `A ∘ A = c ≠ 0`, `I = c^{-1/2} A`
has square `1`, and every intertwiner `B` is `(c⁻¹ d c^{1/2}) I` where `A ∘ B = d`. -/
theorem twistedIntertwinerScalar (n : ℕ) : TwistedIntertwinerScalarStatement n := by
  intro σ P ⟨A, hA0, hA⟩
  -- Schur's lemma for the unitary irreducible representation `P`.
  have schur (B : P.Space →L[ℂ] P.Space) (hB : ∀ g : ComplexGroup n, Commute B (P.action g)) :
      ∃ c : ℂ, B = c • ContinuousLinearMap.id ℂ P.Space :=
    Langlands.Archimedean.exists_eq_scalar_of_unitary_commute P.action P.unitary
      P.irreducible B hB
  -- `A ∘ A = c` with `c ≠ 0`.
  obtain ⟨c, hc⟩ := schur (A ∘L A) (comp_commute_of_twistedIntertwiners σ P hA hA)
  have hAA (x : P.Space) : A (A x) = c • x := by
    simpa using congrArg (fun T : P.Space →L[ℂ] P.Space => T x) hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hA0
    ext x
    exact injective_of_twistedIntertwiner σ P hA0 hA (A x) (by simpa using hAA x)
  -- A square root `s` of `c`, and `I = s⁻¹ A`.
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = c :=
    ⟨c ^ ((2 : ℕ)⁻¹ : ℂ), by exact_mod_cast Complex.cpow_nat_inv_pow c two_ne_zero⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hs.symm)
  refine ⟨s⁻¹ • A, fun g => ?_, ?_, fun B hB => ?_⟩
  · rw [ContinuousLinearMap.smul_comp, hA, ContinuousLinearMap.comp_smul]
  · ext x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, hAA,
      smul_smul, ContinuousLinearMap.id_apply]
    rw [← hs]
    field_simp
    simp
  · -- `A ∘ B = d` by Schur's lemma, so `c B = A ∘ A ∘ B = d A`.
    obtain ⟨d, hd⟩ := schur (A ∘L B) (comp_commute_of_twistedIntertwiners σ P hA hB)
    have hAB (x : P.Space) : A (B x) = d • x := by
      simpa using congrArg (fun T : P.Space →L[ℂ] P.Space => T x) hd
    refine ⟨c⁻¹ * d * s, ?_⟩
    ext x
    have h : c • B x = d • A x := by rw [← hAA, hAB, map_smul]
    simp only [smul_apply, smul_smul]
    rw [mul_assoc (c⁻¹ * d), mul_inv_cancel₀ hs0, mul_one, mul_smul, ← h, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]

end Langlands.RealReductive
