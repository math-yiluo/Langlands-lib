import Langlands.Covering.CentralCoverCompactAverageSmooth

/-! # Left translation of smooth torus sections on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RepresentationGrowth
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.CentralCover

set_option autoImplicit false

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}
  {N : ℕ} {rho : MatrixRepresentation G (Fin N)}

local notation "Hgt" => adelicHeight F G rho
local notation "Nrm" => adelicSourceNorm F G rho

private theorem sourceNorm_mul_left_le (hN : 0 < N) (x g : AdelicGroupPoints F G) :
    Nrm (x * g) ≤ Hgt x * Nrm g := by
  let C : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hC : 0 < C := pow_pos (Nat.cast_pos.mpr hN) _
  apply le_of_mul_le_mul_left _ hC
  calc
    C * Nrm (x * g) = Hgt (x * g) := (adelicHeight_eq_scalar_mul_sourceNorm F G rho _).symm
    _ ≤ Hgt x * Hgt g := adelicHeight_mul_le F G rho hN x g
    _ = C * (Hgt x * Nrm g) := by
      rw [adelicHeight_eq_scalar_mul_sourceNorm F G rho g]
      change Hgt x * (C * Nrm g) = _
      ring

private theorem sourceNorm_rpow_mul_left_le (hN : 0 < N) (R : ℝ) (x g : AdelicGroupPoints F G) :
    Nrm (x * g) ^ R ≤ Hgt x ^ |R| * Nrm g ^ R := by
  have hp (y : AdelicGroupPoints F G) : 0 < Nrm y := adelicSourceNorm_pos F G rho hN y
  have hx : 0 < Hgt x := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN x)
  by_cases hR : 0 ≤ R
  · rw [abs_of_nonneg hR, ← Real.mul_rpow hx.le (hp g).le]
    exact Real.rpow_le_rpow (hp _).le (sourceNorm_mul_left_le hN x g) hR
  · have hinv : Nrm g ≤ Hgt x * Nrm (x * g) := by
      simpa only [inv_mul_cancel_left, adelicHeight_inv] using
        sourceNorm_mul_left_le (rho := rho) hN x⁻¹ (x * g)
    have hb := Real.rpow_le_rpow_of_nonpos (hp g) hinv (le_of_not_ge hR)
    rw [Real.mul_rpow hx.le (hp _).le] at hb
    rw [abs_of_nonpos (le_of_not_ge hR), Real.rpow_neg hx.le, ← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx R)).2 (by rwa [mul_comm])

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Left translation preserves moderate growth through the covering projection. -/
theorem HasModerateGrowth.leftTranslate (hφ : HasModerateGrowth rho π φ) (x : E) :
    HasModerateGrowth rho π (fun e => φ (x * e)) := by
  obtain ⟨C, hC, R, h⟩ := hφ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hmat (g : AdelicGroupPoints F G) : adelicMatrix F G rho g = 1 := by
      apply Units.ext
      ext i
      exact Fin.elim0 i
    refine ⟨C, hC, R, fun e => ?_⟩
    simpa only [adelicSourceNorm, hmat] using h (x * e)
  · have hx : 0 < Hgt (π x) := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN _)
    refine ⟨C * Hgt (π x) ^ |R|, mul_pos hC (Real.rpow_pos_of_pos hx _), R, fun e => ?_⟩
    have hbound := sourceNorm_rpow_mul_left_le (rho := rho) hN R (π x) (π e)
    rw [mul_assoc]
    exact (h (x * e)).trans (by simpa only [map_mul] using mul_le_mul_of_nonneg_left hbound hC.le)

variable [IsAffine G.X.left]

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Left translation preserves finiteness of the right orbit under a fixed compact subgroup. -/
theorem IsInfiniteSubgroupFinite.leftTranslate
    {L : Subgroup (InfiniteAdelicGroupPoints F G)} (hφ : IsInfiniteSubgroupFinite π L φ) (x : E) :
    IsInfiniteSubgroupFinite π L (fun e => φ (x * e)) := by
  let T : (E → ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun f e => f (x * e)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let a (k : infiniteSubgroupPreimage π L) (e : E) := φ (e * k)
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range a)) := hφ
  have ha : Submodule.span ℂ (Set.range fun k : infiniteSubgroupPreimage π L =>
      fun e : E => φ (x * (e * k))) = (Submodule.span ℂ (Set.range a)).map T := by
    rw [Submodule.map_span, ← Set.range_comp]
    apply congrArg (fun b : infiniteSubgroupPreimage π L → E → ℂ =>
      Submodule.span ℂ (Set.range b))
    funext k e
    change φ (x * (e * k)) = φ ((x * e) * k)
    rw [mul_assoc]
  unfold IsInfiniteSubgroupFinite
  rw [ha]
  infer_instance

variable {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {P Q : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom]
  {p : P ⟶ G} {q : Q ⟶ G}
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)

/-- Left translation transports a smooth induced section when the inducing
subgroups and their normalized character laws are transported by conjugation. -/
def CoverSmoothTorusLeftTranslationStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  ∀ (x : E) {Γ Γ' H H' : Subgroup E} (χ : H →* ℂˣ) (χ' : H' →* ℂˣ),
    (∀ g ∈ Γ', x * g * x⁻¹ ∈ Γ) →
    (∀ t' : H', ∃ t : H, (t : E) = x * t' * x⁻¹ ∧
      (χ' t' : ℂ) * hK'.heightPower (halfModulusParameter F Q) (π t') =
        (χ t : ℂ) * hK.heightPower (halfModulusParameter F P) (π t)) →
    ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ,
      (fun e => φ (x * e)) ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ' hK' H' χ'

theorem coverSmoothTorusLeftTranslation :
    CoverSmoothTorusLeftTranslationStatement (rho := rho) (π := π) hsmooth hcalc hK hK' := by
  intro x Γ Γ' H H' χ χ' hΓ hH φ hφ
  obtain ⟨⟨hInv, hSm, hZ, hGrowth⟩, hχ⟩ := hφ
  refine ⟨⟨?_, hSm.leftTranslate x, hZ.leftTranslate hsmooth hcalc x, hGrowth.leftTranslate x⟩, ?_⟩
  · intro g hg e
    change φ (x * (g * e)) = φ (x * e)
    rw [show x * (g * e) = (x * g * x⁻¹) * (x * e) by group]
    exact hInv _ (hΓ g hg) _
  · intro t' e
    obtain ⟨t, ht, hweight⟩ := hH t'
    change φ (x * (t' * e)) =
      (χ' t' : ℂ) * hK'.heightPower (halfModulusParameter F Q) (π t') * φ (x * e)
    rw [show x * (t' * e) = t * (x * e) by rw [ht]; group, hweight]
    exact hχ t (x * e)

end Langlands.Covering.CentralCover
