import Langlands.Representation.Archimedean.CoverOppositePeakWeight
import Langlands.Representation.Archimedean.FiniteDimensionalCoefficientAlgebra

/-!
# Compact finiteness of the opposite weight

The determinant of a matrix of real matrix coefficients is itself a
finite-dimensional coefficient. This also applies after pullback to a cover.
-/

set_option autoImplicit false

noncomputable section

open Langlands.Archimedean

namespace Langlands.RealReductive.ParabolicPair

universe u v w

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "C" => contractionSpace P.regularUnit⁻¹

/-- Every group pullback of the compact opposite weight is a real
finite-dimensional matrix coefficient. -/
theorem isFiniteDimensionalCoefficient_compactOppositeWeight
    {K : Type w} [Group K] (r : K →* R.maximalCompact) :
    IsFiniteDimensionalCoefficient.{u} (fun k => P.compactOppositeWeight (r k)) := by
  classical
  let a := R.toUnits.comp (R.maximalCompact.subtype.comp r)
  let ρ : Representation ℝ K 𝔸 := {
    toFun k := LinearMap.mulRight ℝ (↑((a k)⁻¹ : 𝔸ˣ) : 𝔸)
    map_one' := by
      ext x
      simp
    map_mul' g h := by
      ext x
      simp [mul_inv_rev, mul_assoc, Module.End.mul_apply] }
  let b := Module.finBasis ℝ C
  let L (i j : Fin (Module.finrank ℝ C)) : 𝔸 →ₗ[ℝ] ℝ :=
    (b.coord i).comp ((LinearMap.applyₗ (b j)).comp P.oppositeCompression)
  let A := finiteDimensionalCoefficientAlgebra.{u} K
  have hL (i j : Fin (Module.finrank ℝ C)) :
      (fun k => L i j (↑(a k)⁻¹ : 𝔸)) ∈ A := by
    change IsFiniteDimensionalCoefficient.{u} _
    convert isFiniteDimensionalCoefficient_coefficient ρ (1 : 𝔸) (L i j) using 1
    funext k
    change L i j (↑(a k)⁻¹ : 𝔸) = L i j (1 * (↑(a k)⁻¹ : 𝔸))
    rw [one_mul]
  let d : K → ℝ := fun k => (P.oppositeCompression (↑(a k)⁻¹ : 𝔸)).det
  have hd : d ∈ A := by
    have he : d = ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ C)),
        (fun _ : K => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K → ℝ) *
          ∏ i, (fun k => L (σ i) i (↑(a k)⁻¹ : 𝔸)) := by
      funext k
      change (P.oppositeCompression (↑(a k)⁻¹ : 𝔸)).det = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
      simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, L,
        LinearMap.toMatrix_apply, LinearMap.comp_apply]
      rfl
    rw [he]
    exact A.sum_mem fun σ _ => A.mul_mem (A.algebraMap_mem _) (A.prod_mem fun i _ => hL (σ i) i)
  change d ^ 2 ∈ A
  exact A.pow_mem hd 2

private theorem finiteDimensional_leftTranslate_of_real_coefficient {K : Type w} [Group K]
    {f : K → ℝ} (hf : IsFiniteDimensionalCoefficient.{u} f) :
    FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun g : K => fun k => (f (g⁻¹ * k) : ℂ))) := by
  obtain ⟨V, hAdd, hModule, hFinite, ρ, v, ℓ, rfl⟩ := hf
  let _ := hAdd
  let _ := hModule
  let _ := hFinite
  let b := Module.finBasis ℝ (Module.Dual ℝ V)
  let F (i : Fin (Module.finrank ℝ (Module.Dual ℝ V))) : K → ℂ :=
    fun k => (b i (ρ k v) : ℂ)
  let S := Submodule.span ℂ (Set.range F)
  have : FiniteDimensional ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range F)
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  let η := ℓ.comp (ρ g⁻¹)
  have h : (fun k => (ℓ (ρ (g⁻¹ * k) v) : ℂ)) =
      ∑ i, (b.repr η i : ℂ) • F i := by
    funext k
    have he := congrArg (fun φ : Module.Dual ℝ V => (φ (ρ k v) : ℂ)) (b.sum_repr η)
    simpa only [η, F, LinearMap.sum_apply, LinearMap.smul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, smul_eq_mul, Pi.smul_apply, Finset.sum_apply, map_mul,
      Module.End.mul_apply, LinearMap.comp_apply] using he.symm
  change (fun k => (ℓ (ρ (g⁻¹ * k) v) : ℂ)) ∈ S
  rw [h]
  exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

variable {E : Type w} [Group E] (p : E →* G)

/-- The compact opposite weight lifted through the projection of the compact subgroup. -/
def coverCompactOppositeWeight (k : R.coverMaximalCompact p) : ℝ :=
  P.compactOppositeWeight ⟨p k, k.2⟩

/-- The complexified compact weight on the cover has finite-dimensional left translation span. -/
theorem finiteDimensional_leftTranslate_coverCompactOppositeWeight :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun g : R.coverMaximalCompact p =>
        fun k => (P.coverCompactOppositeWeight p (g⁻¹ * k) : ℂ))) := by
  let r := (p.comp (R.coverMaximalCompact p).subtype).codRestrict R.maximalCompact Subtype.property
  exact finiteDimensional_leftTranslate_of_real_coefficient
    (P.isFiniteDimensionalCoefficient_compactOppositeWeight r)

end Langlands.RealReductive.ParabolicPair
