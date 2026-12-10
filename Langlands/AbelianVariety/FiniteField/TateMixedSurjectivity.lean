import Langlands.AbelianVariety.FiniteField.TateFiniteFieldSurjectivity
import Langlands.AbelianScheme.ProductAbelianScheme
import Langlands.GroupScheme.Torus.InducedProducts
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Rational Tate intertwiners of two abelian schemes at a splitting prime -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.Tate.PrimeAdic

variable {k : Type u} [Field k] [Finite k]
variable (A B : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "T" => Scheme.specAlgebraicClosure k
local notation "V[" X "]" => Rational X T ℓ
local notation "ρ[" f "]" => rationalMap T ℓ f
local notation "π[" X "]" => rationalTateFrobenius X ℓ

private theorem rationalTateMap_intertwines {X Y : AbelianScheme (Spec (.of k))}
    (f : X ⟶ Y) (x : V[X]) : ρ[f] (π[X] x) = π[Y] (ρ[f] x) := by
  have h : (ρ[f]).comp (π[X]) = (π[Y]).comp (ρ[f]) := by
    change (ρ[f]).comp (ρ[(fieldFrobenius X).asHom]) =
      (ρ[(fieldFrobenius Y).asHom]).comp (ρ[f])
    rw [← rationalMap_comp, ← rationalMap_comp, fieldFrobenius_naturality]
  exact LinearMap.congr_fun h x

omit [Finite k] in
/-- Scalar extension of the rational Tate map on `Hom0 A B` from `ℚ` to `ℚ_[ℓ]`. -/
def extendRationalTateHomMap :
    ℚ_[ℓ] ⊗[ℚ] Hom0 A B →ₗ[ℚ_[ℓ]] (V[A] →ₗ[ℚ_[ℓ]] V[B]) :=
  (rationalHomMap T ℓ : Hom0 A B →ₗ[ℚ] (V[A] →ₗ[ℚ_[ℓ]] V[B])).liftBaseChange ℚ_[ℓ]

set_option backward.isDefEq.respectTransparency false in
private theorem rationalTateHomFrobenius_le_range_of_split
    [Module.Finite ℚ (AbelianScheme.End0 (AbelianScheme.prod A B))]
    (hℓ : (ℓ : k) ≠ 0)
    (hs : ((frobeniusMinimalPolynomial (AbelianScheme.prod A B)).map
      (algebraMap ℚ ℚ_[ℓ])).Splits) :
    rationalTateHomFrobenius A B ℓ ≤ (extendRationalTateHomMap A B ℓ).range := by
  let P := AbelianScheme.prod A B
  let iA : A ⟶ P := CommGroupScheme.prodInl A.toCommGroupScheme B.toCommGroupScheme
  let iB : B ⟶ P := CommGroupScheme.prodInr A.toCommGroupScheme B.toCommGroupScheme
  let pA : P ⟶ A := CommGroupScheme.prodFst A.toCommGroupScheme B.toCommGroupScheme
  let pB : P ⟶ B := CommGroupScheme.prodSnd A.toCommGroupScheme B.toCommGroupScheme
  intro f hf
  let g : Module.End ℚ_[ℓ] (V[P]) := (ρ[iB]).comp (f.comp (ρ[pA]))
  have hg : g ∈ Subalgebra.centralizer ℚ_[ℓ] ({π[P]} : Set (Module.End ℚ_[ℓ] (V[P]))) := by
    apply (Subalgebra.mem_centralizer_iff ℚ_[ℓ]).mpr
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    apply LinearMap.ext
    intro x
    change π[P] (ρ[iB] (f (ρ[pA] x))) = ρ[iB] (f (ρ[pA] (π[P] x)))
    rw [rationalTateMap_intertwines ℓ pA, mem_linearIntertwiners_iff.mp hf,
      rationalTateMap_intertwines ℓ iB]
  rw [← extendRationalTateEndAction_range_eq_centralizer_of_finiteField P ℓ hℓ hs] at hg
  obtain ⟨z, hz⟩ := hg
  let E := extendRationalTateEndAction P ℓ
  let F := extendRationalTateHomMap A B ℓ
  have hcut (y : ℚ_[ℓ] ⊗[ℚ] AbelianScheme.End0 P) : (ρ[pB]).comp ((E y).comp (ρ[iA])) ∈ F.range := by
    induction y using TensorProduct.inductionOn with
    | tmul c e =>
      refine ⟨c ⊗ₜ[ℚ] comp0 A P B (comp0 A P P (homToHom0 iA) e.asHom) (homToHom0 pB), ?_⟩
      change c • rationalHomMap T ℓ
        (Rationalization.comp A P B (Rationalization.comp A P P
          (Rationalization.ofHom iA) e.asHom) (Rationalization.ofHom pB)) =
          (ρ[pB]).comp ((E (c ⊗ₜ[ℚ] e)).comp (ρ[iA]))
      rw [rationalHomMap_comp, rationalHomMap_comp, rationalHomMap_ofHom, rationalHomMap_ofHom]
      change _ = (ρ[pB]).comp ((extendRationalTateEndAction P ℓ (c ⊗ₜ[ℚ] e)).comp (ρ[iA]))
      rw [extendRationalTateEndAction_tmul, rationalEndAction_apply, LinearMap.smul_comp,
        LinearMap.comp_smul]
    | add y z hy hz =>
      have hE : E (y + z) = E y + E z := map_add E y z
      rw [hE, LinearMap.add_comp, LinearMap.comp_add]
      exact add_mem hy hz
  have hiA : iA ≫ pA = 𝟙 A :=
    CommGroupScheme.prodInl_fst A.toCommGroupScheme B.toCommGroupScheme
  have hiB : iB ≫ pB = 𝟙 B :=
    CommGroupScheme.prodInr_snd A.toCommGroupScheme B.toCommGroupScheme
  have hback : (ρ[pB]).comp (g.comp (ρ[iA])) = f := by
    have hA : (ρ[pA]).comp (ρ[iA]) = LinearMap.id := by
      rw [← rationalMap_comp, hiA, rationalMap_id]
    have hB : (ρ[pB]).comp (ρ[iB]) = LinearMap.id := by
      rw [← rationalMap_comp, hiB, rationalMap_id]
    apply LinearMap.ext
    intro x
    change ρ[pB] (ρ[iB] (f (ρ[pA] (ρ[iA] x)))) = f x
    have hAx : ρ[pA] (ρ[iA] x) = x := LinearMap.congr_fun hA x
    have hBx : ρ[pB] (ρ[iB] (f x)) = f x := LinearMap.congr_fun hB (f x)
    rw [hAx, hBx]
  have he : E z = g := hz
  simpa only [he, hback] using hcut z

/-- At an invertible prime splitting the Frobenius polynomial of the product,
the dimension of mixed Tate intertwiners is at most the integral Hom rank. -/
theorem finrank_rationalTateHomFrobenius_le_of_split
    [Module.Free ℤ (A ⟶ B)] [Module.Finite ℤ (A ⟶ B)]
    [Module.Finite ℚ (AbelianScheme.End0 (AbelianScheme.prod A B))]
    (hℓ : (ℓ : k) ≠ 0)
    (hs : ((frobeniusMinimalPolynomial (AbelianScheme.prod A B)).map
      (algebraMap ℚ ℚ_[ℓ])).Splits) :
    finrank ℚ_[ℓ] (rationalTateHomFrobenius A B ℓ) ≤ finrank ℤ (A ⟶ B) := by
  let F := extendRationalTateHomMap A B ℓ
  have h := rationalTateHomFrobenius_le_range_of_split A B ℓ hℓ hs
  calc
    finrank ℚ_[ℓ] (rationalTateHomFrobenius A B ℓ) ≤ finrank ℚ_[ℓ] F.range :=
      LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective h)
    _ ≤ finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] Hom0 A B) :=
      LinearMap.finrank_range_le F
    _ = finrank ℤ (A ⟶ B) := by
      rw [Module.finrank_baseChange]
      exact Module.finrank_baseChange

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.rationalTateMap_intertwines
#print axioms Langlands.AbelianVariety.extendRationalTateHomMap
#print axioms Langlands.AbelianVariety.rationalTateHomFrobenius_le_range_of_split
#print axioms Langlands.AbelianVariety.finrank_rationalTateHomFrobenius_le_of_split
