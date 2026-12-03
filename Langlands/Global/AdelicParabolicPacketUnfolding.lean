import Langlands.Global.AdelicEisensteinSeries
import Langlands.Global.AdelicParabolicPeriodVanishing
import Langlands.Global.LeftCosetPeriodizationUnfolding

/-! # Unfolding a parabolic packet on the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  (p : P ⟶ G)

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "Γ₀" => rationalSubgroup F G
local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "Cosets" => EisensteinConstantTerm.AmbientCosets Γ Λ

private def rationalNormOneEquiv : Γ ≃* Γ₀ :=
  MulEquiv.ofBijective (rationalNormOneSubgroupInclusion F G)
    ⟨rationalNormOneSubgroupInclusion_injective F G, by
      rintro ⟨_, ⟨a, rfl⟩⟩
      exact ⟨⟨rationalNormOne F G a, ⟨a, rfl⟩⟩, rfl⟩⟩

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem mem_parabolicRationalSubgroup_iff (z : Γ) :
    rationalNormOneEquiv (F := F) (G := G) z ∈ parabolicRationalSubgroup F p ↔ z.val ∈ Λ := by
  change z.val.val ∈ (rationalSubgroup F P).map (map F P G p).toMonoidHom ↔ z.val ∈ Λ
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    exact ⟨rationalNormOne F P a, ⟨a, rfl⟩, Subtype.ext ha⟩
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    exact ⟨rational F P a, ⟨a, rfl⟩, congrArg Subtype.val ha⟩

/-- Every principal point is norm one. The norm-one parabolic cosets are the
same rational cosets used in the defining Eisenstein series. -/
def normOneParabolicRationalCosetsEquiv : Cosets ≃ ParabolicRationalCosets F p :=
  Quotient.congr (rationalNormOneEquiv (F := F) (G := G)).toEquiv fun a b => by
    simp only [QuotientGroup.rightRel_apply]
    exact (mem_parabolicRationalSubgroup_iff p (b * a⁻¹)).symm

/-- Sum a parabolic section over the same rational cosets as the defining
Eisenstein series. -/
def parabolicRationalPeriodization (f : A → ℂ) (g : A) : ℂ :=
  ∑' c : ParabolicRationalCosets F p, f ((c.out : Γ₀).val * g)

private theorem parabolicRationalPeriodization_normOne (f : A → ℂ)
    (hf : IsLeftInvariantUnder F G (rationalImage F p) f) (g : A₁) :
    parabolicRationalPeriodization p f g.val = ∑' c : Cosets, f ((c.out : Γ).val * g).val := by
  let e := normOneParabolicRationalCosetsEquiv (F := F) p
  let eΓ := rationalNormOneEquiv (F := F) (G := G)
  unfold parabolicRationalPeriodization
  rw [← e.tsum_eq]
  apply tsum_congr
  intro c
  have hmk : Quotient.mk (QuotientGroup.rightRel (parabolicRationalSubgroup F p))
      (eΓ c.out) = e c := by
    change e (Quotient.mk _ c.out) = e c
    rw [Quotient.out_eq]
  let v : Γ₀ := (e c).out * (eΓ c.out)⁻¹
  have hv : v ∈ parabolicRationalSubgroup F p :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (hmk.trans (Quotient.out_eq _).symm))
  have hvP : v.val ∈ rationalImage F p := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hv
    exact ⟨a, ha⟩
  have he : ((e c).out : Γ₀).val * g.val = v.val * ((c.out : Γ).val * g).val := by
    change ((e c).out : Γ₀).val * g.val = v.val * ((eΓ c.out).val * g.val)
    simp only [v, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [he, hf v.val hvP]

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem parabolicRationalNormOne_le : (Λ : Subgroup A₁) ≤ Γ := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨P.affinePointsTarget p _ a, (mapNormOne_rationalNormOne F P G p a).symm⟩

/-- Pair the periodization of a parabolic section against a rational-invariant
test on the norm-one adelic quotient. Absolute integrability of the product
on the parabolic rational quotient permits unfolding the pairing. -/
theorem integral_parabolicRationalPeriodization_mul_conj (f test : A → ℂ)
    (hfm : Measurable f) (htm : Measurable test)
    (hf : IsLeftInvariantUnder F G (rationalImage F p) f)
    (ht : IsLeftInvariantUnder F G Γ₀ test)
    (hInt : Integrable (fun q : LeftCosetSpace Λ => f q.out.val * (starRingEnd ℂ) (test q.out.val))
      (LeftCosetSpace.haarQuotientMeasure Λ (isDiscrete_parabolicRationalNormOneSubgroup p))) :
    let b := fun q : NormOneRationalQuotient F G =>
      parabolicRationalPeriodization p f q.out.val * (starRingEnd ℂ) (test q.out.val)
    Integrable b (normOneRationalQuotientHaarMeasure F G) ∧
      (∫ q, b q ∂normOneRationalQuotientHaarMeasure F G) =
        ∫ q : LeftCosetSpace Λ, f q.out.val * (starRingEnd ℂ) (test q.out.val)
          ∂LeftCosetSpace.haarQuotientMeasure Λ (isDiscrete_parabolicRationalNormOneSubgroup p) := by
  intro b
  let g (x : A₁) := f x.val * (starRingEnd ℂ) (test x.val)
  have hgm : Measurable g :=
    (hfm.comp measurable_subtype_coe).mul
      (Complex.continuous_conj.measurable.comp (htm.comp measurable_subtype_coe))
  have hg (l : A₁) (hl : l ∈ Λ) (x : A₁) : g (l * x) = g x := by
    have hΓ := parabolicRationalNormOne_le p hl
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hl
    change f (l.val * x.val) * (starRingEnd ℂ) (test (l.val * x.val)) = _
    have hr : l.val ∈ Γ₀ := (rationalNormOneSubgroupInclusion F G ⟨l, hΓ⟩).property
    rw [hf _ ⟨a, congrArg Subtype.val ha⟩, ht l.val hr]
  have hdom := LeftCosetSpace.integral_periodization_eq Λ Γ (parabolicRationalNormOne_le p)
    (isDiscrete_rationalNormOneSubgroup F G) Measure.haar hgm hg hInt
  have heq : b = LeftCosetSpace.periodization Λ Γ g := by
    funext q
    unfold b
    rw [parabolicRationalPeriodization_normOne p f hf, ← tsum_mul_right]
    apply tsum_congr
    intro c
    let c₀ : A₁ := (c.out : Γ).val
    change f (c₀ * q.out).val * (starRingEnd ℂ) (test q.out.val) =
      f (c₀ * q.out).val * (starRingEnd ℂ) (test (c₀.val * q.out.val))
    have hr : c₀.val ∈ Γ₀ := (rationalNormOneSubgroupInclusion F G c.out).property
    rw [ht c₀.val hr]
  rw [heq]
  exact hdom

end Langlands.Global
