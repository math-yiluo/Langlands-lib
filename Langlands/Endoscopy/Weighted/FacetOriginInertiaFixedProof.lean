import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.FacetOriginTameCoords
import Langlands.Endoscopy.Weighted.FacetOriginInertiaLie
import Langlands.Endoscopy.Weighted.FacetOriginTorusTangent
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusAction
import Langlands.Endoscopy.Weighted.FacetOriginGaloisLifts
import Langlands.Endoscopy.Weighted.FacetWeightDetection

/-! # Corrected inertia and the reduction of the full fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie
open TransportGeneration

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ} {t : Transport R k} {w : Words W} {N : ℕ}
  {Γ : GeometricGrading t v w}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

/-- Each power of the grading automorphism still acts on the torus through
some inertia operator, by iteration of the standard torus condition. -/
private theorem inertiaTorus_pow (ht : C.Realizes t) (hΓ : Γ.Standard) (c : ℕ) :
    ∃ τ : TameOperator k, ∀ h, ∃ h', Γ.S.autPoints (Γ.θ ^ c) (Γ.S.point h) = Γ.S.point h' ∧
      ∀ χ : D.X, (Lie.characterValue (Γ.S.L.weight χ) h : kbar) =
        (Lie.characterValue (Γ.S.L.weight (t.weight τ χ)) h' : kbar) := by
  obtain ⟨⟨gam, ξ⟩, hgam, hT⟩ := hΓ.inertia
  change gam = 1 at hgam
  subst gam
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B (⟨1, ξ⟩ : TameOperator k)
  refine ⟨⟨1, ξ ^ c⟩, ?_⟩
  induction c with
  | zero =>
    intro h
    refine ⟨h, ?_, fun χ => ?_⟩
    · rw [pow_zero, Γ.S.autPoints_one]
    · have h1 : t.weight ⟨1, 1⟩ = 1 := WeightImage.weight_eq_one ht realizedBy_one
        (GaloisPoint.conjugate_one F K C.G C.g) (by rw [inv_one, map_one])
      rw [pow_zero, h1]
      rfl
  | succ c ih =>
    have hm : t.weight ⟨1, ξ ^ (c + 1)⟩ = t.weight ⟨1, ξ⟩ * t.weight ⟨1, ξ ^ c⟩ :=
      WeightImage.weight_mul ht hσ (realizedBy_pow hσ c) (by
        rw [← pow_succ']; exact realizedBy_pow hσ (c + 1))
    intro h
    obtain ⟨h', hh', hχ⟩ := ih h
    obtain ⟨h'', hh'', hχ'⟩ := hT h'
    refine ⟨h'', ?_, fun χ => ?_⟩
    · rw [pow_succ', Γ.S.autPoints_mul, hh', hh'']
    · rw [hm, hχ χ]
      exact hχ' _

/-- The inertia operator selected by the period component acts on torus points
through the same lattice map as the corresponding power of `θ`. -/
theorem GeometricGrading.inertiaTorus_of_component (hg : WaldspurgerGood N (ringChar k))
    (hrk : Module.finrank ℤ D.X ≤ N) (ht : C.Realizes t)
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) (hΓ : Γ.Standard)
    {ξ : TameRoots kbar (ringChar k)} {c : ℕ} (hξ : ξ.component Γ.periodIndex = (Γ.ζ ^ c)⁻¹) :
    ∀ h, ∃ h', Γ.S.autPoints (Γ.θ ^ c) (Γ.S.point h) = Γ.S.point h' ∧
      ∀ χ : D.X, (Lie.characterValue (Γ.S.L.weight χ) h : kbar) =
        (Lie.characterValue (Γ.S.L.weight (t.weight ⟨1, ξ⟩ χ)) h' : kbar) := by
  obtain ⟨τ, hT⟩ := inertiaTorus_pow ht hΓ c
  have he := Γ.S.toral_of_aut _ _ hT (Γ.autLie_pow_expand htame hξ)
  rw [Transport.weight_eq_of_toral hg hrk ht (τ₁ := ⟨1, ξ⟩) (τ₂ := τ) he]
  exact hT

namespace Chart.OriginModel

variable (M : C.OriginModel Γ.S)

/-- The reduction of a corrected inertia image is obtained by applying the
power of `θ` prescribed by the component at the grading period. -/
theorem reduce_of_isGaloisImage_component (hg : WaldspurgerGood N (ringChar k))
    (hrk : Module.finrank ℤ D.X ≤ N) (ht : C.Realizes t) (hv : t.Position v)
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) (hΓ : Γ.Standard)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} {σ : Gal(K/F)}
    (hh : C.Shift v h) {ξ : TameRoots kbar (ringChar k)}
    (hσ : (⟨1, ξ⟩ : TameOperator k).RealizedBy B σ)
    {c : ℕ} (hξ : ξ.component Γ.periodIndex = (Γ.ζ ^ c)⁻¹) (x y : M.model.integralSections)
    (hy : M.IsGaloisImage σ (C.originCorrection h σ) x y) :
    M.reduce y = Γ.S.autPoints (Γ.θ ^ c) (M.reduce x) := by
  let Φ := Γ.S.autPointsHom (Γ.θ ^ c)
  have hΦ : OriginCoords.IntertwinesAdjoint Γ.S t v ⟨1, ξ⟩ Φ := by
    intro g z z' he
    rw [sAct_inertia, ← Γ.autLie_pow_expand htame hξ, ← Γ.autLie_pow_expand htame hξ,
      he, OriginCoords.autLie_adjoint]
    rfl
  have had := M.adjoint_reduce_conj_tame ht hv hσ hh Φ hΦ
  have hT := M.exists_isGaloisImage_torus ht hσ h Φ
    (GeometricGrading.inertiaTorus_of_component hg hrk ht htame hΓ hξ)
  exact M.reduce_of_isGaloisImage σ _ (M.exists_isGaloisImage ht hσ hv hh) Φ had hT x y hy

/-- Every corrected inertia operator preserves the reduction of a section
whose reduction is fixed by `θ`. -/
theorem reduce_of_isGaloisImage_inertia (hg : WaldspurgerGood N (ringChar k))
    (hrk : Module.finrank ℤ D.X ≤ N) (ht : C.Realizes t) (hv : t.Position v)
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) (hΓ : Γ.Standard)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} {σ : Gal(K/F)}
    (hh : C.Shift v h) {τ : TameOperator k} (hσ : τ.RealizedBy B σ) (hτ : τ.gamma = 1)
    (x y : M.model.integralSections) (hy : M.IsGaloisImage σ (C.originCorrection h σ) x y)
    (hx : Γ.S.autPoints Γ.θ (M.reduce x) = M.reduce x) : M.reduce y = M.reduce x := by
  obtain ⟨gam, ξ⟩ := τ
  change gam = 1 at hτ
  subst gam
  have hpow : (ξ.component Γ.periodIndex)⁻¹ ^ Γ.m = 1 := by
    rw [inv_pow, show ξ.component Γ.periodIndex ^ Γ.m = 1 from
      tameRoots_component_pow ξ Γ.periodIndex, inv_one]
  obtain ⟨c, -, hc⟩ := Γ.primitive.eq_pow_of_pow_eq_one hpow
  have hξ : ξ.component Γ.periodIndex = (Γ.ζ ^ c)⁻¹ := by rw [hc, inv_inv]
  rw [M.reduce_of_isGaloisImage_component hg hrk ht hv htame hΓ hh hσ hξ x y hy,
    Γ.S.autPoints_pow]
  exact Function.iterate_fixed hx c

end Chart.OriginModel

/-- The full fixer reduces to points fixed by the grading automorphism. -/
theorem originInertiaFixed : OriginInertiaFixedStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hg hrk _ ht hv htame Γ hΓ M h hle hh g
  obtain ⟨ξ, hξ⟩ := Γ.exists_inertia_root
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B (⟨1, ξ⟩ : TameOperator k)
  obtain ⟨x, hx, hy⟩ := M.exists_fixer_section_corrected hle g σ
  have he := M.reduce_of_isGaloisImage_component hg hrk ht hv htame hΓ hh hσ
    (c := 1) (by rw [pow_one]; exact hξ) x x hy
  rw [hx, pow_one] at he
  exact he.symm

end Langlands.Endoscopy.Weighted.Facet
