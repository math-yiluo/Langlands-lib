import Langlands.Geometry.Building.Admissible.ScalarExtension.Rescale

/-! # The affine equivalence and root filtrations of a rescaled apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The rescaled root function multiplies each finite value by `c` and fixes `⊤`. -/
theorem RootFunctionFamily.rescale_apply_eq_map (c : ℝ) (φ : RootFunctionFamily S G)
    (a : characterLattice S) (g : rationalPoints G) :
    φ.rescale c a g = WithTop.map (c * ·) (φ a g) :=
  rfl

variable [IsAffineHom G.X.hom] {i : S.toGrp ⟶ G} [Mono i.hom.hom.left]

namespace KPApartmentData

variable {ω : kˣ → ℝ} (D : KPApartmentData i ω) {c : ℝ} (hc : 0 < c)

theorem rescalePoint_surjective :
    Function.Surjective (rescalePoint (D := D) hc) := by
  rintro ⟨_, φ, hφ, rfl⟩
  exact ⟨⟨φ, hφ⟩, rfl⟩

theorem rescalePoint_vadd (v : TranslationSpace i) (x : D.Apartment) :
    rescalePoint hc (v +ᵥ x) = (c • v) +ᵥ rescalePoint hc x :=
  Submodule.Quotient.induction_on _ v fun w => by
    rw [← Submodule.Quotient.mk_smul]
    exact Apartment.ext (RootFunctionFamily.rescale_vadd c w x.val)

/-- The rescaled point map as an affine equivalence; its linear part is multiplication by `c`. -/
def rescaleAffineEquiv : D.Apartment ≃ᵃ[ℝ] (D.rescale c hc).Apartment where
  toEquiv := Equiv.ofBijective (rescalePoint hc)
    ⟨rescalePoint_injective hc, D.rescalePoint_surjective hc⟩
  linear := LinearEquiv.smulOfNeZero ℝ (TranslationSpace i) c hc.ne'
  map_vadd' x v := D.rescalePoint_vadd hc v x

@[simp] theorem rescaleAffineEquiv_apply (x : D.Apartment) :
    D.rescaleAffineEquiv hc x = rescalePoint hc x :=
  rfl

theorem rescaleAffineEquiv_linear (v : TranslationSpace i) :
    (D.rescaleAffineEquiv hc).linear v = c • v :=
  rfl

theorem rescaleAffineEquiv_smul (n : normalizerPoints i) (x : D.Apartment) :
    D.rescaleAffineEquiv hc (n • x) = n • D.rescaleAffineEquiv hc x :=
  rescalePoint_smul hc n x

/-- The rescaled filtration at depth `c * r` is the original filtration at depth `r`. -/
theorem filtration_rescalePoint (x : D.Apartment) (a : characterLattice S) (r : ℝ) :
    (D.rescale c hc).filtration (rescalePoint hc x) a (c * r) = D.filtration x a r := by
  ext g
  simp only [mem_filtration, rescalePoint_val, RootFunctionFamily.rescale_apply_eq_map]
  refine and_congr_right fun _ => ?_
  cases x.val a g using WithTop.recTopCoe with
  | top => simp only [WithTop.map_top, le_top]
  | coe y =>
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    exact mul_le_mul_iff_right₀ hc

end KPApartmentData

/-- Rescaling an apartment and its scalar-order convention by `c > 0` multiplies
the depths of every root filtration by `c`. -/
def RescaleApartmentFiltrationStatement : Prop :=
  ∀ {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω : kˣ → ℝ} (D : KPApartmentData i ω)
    {c : ℝ} (hc : 0 < c) (x : D.Apartment) (a : characterLattice S) (r : ℝ),
    (D.rescale c hc).filtration (D.rescaleAffineEquiv hc x) a (c * r) = D.filtration x a r

theorem rescaleApartmentFiltration : RescaleApartmentFiltrationStatement.{u} :=
  fun D _ hc x a r => D.filtration_rescalePoint hc x a r

end Langlands.Geometry.Building
