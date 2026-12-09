import Langlands.Cohomology.ArtinComparison.ComplexAnalyticClosedGeneration
import Langlands.Cohomology.ArtinComparison.SheafSectionMultiplicationStalk
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Closed analytic support of the kernel and cokernel of section multiplication -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

local notation "𝒪[" Y "]" => complexHolomorphicRings Y
local notation "A[" Y "]" => complexRingedSpace Y
local notation "St[" Y ", " x "]" => stalkFunctor (𝒪[Y]) x

private abbrev stalkRing (Y : Over (Spec (.of ℂ))) (x : complexPoints Y) : RingCat :=
  TopCat.Presheaf.stalk (complexHolomorphicRings Y).obj x

local notation "R[" Y ", " x "]" => stalkRing Y x

variable {X Y : Over (Spec (.of ℂ))} (i : X ⟶ Y) [IsClosedImmersion i.left]

set_option backward.isDefEq.respectTransparency false in
private theorem germ_annihilates_stalk_of_essImage {M : SheafOfModules.{0} (𝒪[Y])}
    (hM : (complexModulePushforward i).essImage M)
    {U : Opens (complexPoints Y)} {a : (𝒪[Y]).obj.obj (op U)}
    (ha : (complexHolomorphicRingMap i).hom.app (op U) a = 0)
    (x : complexPoints Y) (hx : x ∈ U) (v : (St[Y, x]).obj M) :
    TopCat.Presheaf.germ (𝒪[Y]).obj U x hx a • v = 0 := by
  obtain ⟨V, hVU, hxV, m, hm⟩ := TopCat.Presheaf.exists_le_germ_eq M.val.presheaf v hx
  let j : V ⟶ U := homOfLE hVU
  let b := (𝒪[Y]).obj.map j.op a
  have hb : (complexHolomorphicRingMap i).hom.app (op V) b = 0 := by
    change (CategoryTheory.NatTrans.app (complexHolomorphicRingMap i).hom (op V))
      ((𝒪[Y]).obj.map j.op a) = _
    rw [← ConcreteCategory.comp_apply, (complexHolomorphicRingMap i).hom.naturality,
      ConcreteCategory.comp_apply, ha, map_zero]
  have hz := (complexModulePushforward_essImage_iff i M).mp hM V b hb m
  rw [← hm, ← TopCat.Presheaf.germ_res_apply (𝒪[Y]).obj j x hxV a]
  change TopCat.Presheaf.germ (𝒪[Y]).obj V x hxV b •
    TopCat.Presheaf.germ M.val.presheaf V x hxV m = 0
  rw [← germ_hom_smul (𝒪[Y]) x M.val V hxV b m, hz, map_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem essImage_of_germ_annihilates_stalk {M : SheafOfModules.{0} (𝒪[Y])}
    (hM : ∀ (U : Opens (complexPoints Y)) (a : (𝒪[Y]).obj.obj (op U)),
      (complexHolomorphicRingMap i).hom.app (op U) a = 0 →
      ∀ (x : complexPoints Y) (hx : x ∈ U) (v : (St[Y, x]).obj M),
        TopCat.Presheaf.germ (𝒪[Y]).obj U x hx a • v = 0) :
    (complexModulePushforward i).essImage M := by
  apply (complexModulePushforward_essImage_iff i M).mpr
  intro U a ha m
  apply TopCat.Presheaf.section_ext ((toTopSheaf (𝒪[Y])).obj M) U
  intro x hx
  change TopCat.Presheaf.germ M.val.presheaf U x hx (a • m) =
    TopCat.Presheaf.germ M.val.presheaf U x hx 0
  rw [germ_hom_smul, map_zero]
  exact hM U a ha x hx (TopCat.Presheaf.germ M.val.presheaf U x hx m)

set_option backward.isDefEq.respectTransparency false in
private theorem eq_mul_stalkScalar_of_annihilates_sectionCokernel
    {L : SheafOfModules.{0} (𝒪[Y])} (s : SheafOfModules.unit (𝒪[Y]) ⟶ L)
    (x : complexPoints Y) (e : ((St[Y, x]).obj L : Type) ≃ₗ[R[Y, x]] (R[Y, x] : Type))
    (a : R[Y, x]) (ha : ∀ v : (St[Y, x]).obj (cokernel s), a • v = 0) :
    ∃ b : R[Y, x], a = Mul.mul (α := R[Y, x]) b (sheafSectionStalkScalar (A[Y]) x s e) := by
  let T := St[Y, x]
  let u := LocallyFreeRank.unitStalkLEquiv (𝒪[Y]).obj x
  have h : (T.map (cokernel.π s)).hom (a • e.symm 1) = 0 := by
    rw [map_smul]
    exact ha _
  let S := ShortComplex.mk s (cokernel.π s) (cokernel.condition s)
  have hS : (S.map T).Exact :=
    (exact_iff_stalkFunctor_map_exact S).mp (ShortComplex.exact_cokernel s) x
  obtain ⟨m, hm⟩ := (S.map T).moduleCat_exact_iff.mp hS (a • e.symm 1) h
  change (T.map s).hom m = _ at hm
  refine ⟨u m, ?_⟩
  have hu : u m • u.symm (1 : R[Y, x]) = m := by
    apply u.injective
    simp
  calc
    a = e (a • e.symm 1) := by simp
    _ = e ((T.map s).hom m) := by rw [hm]
    _ = e ((T.map s).hom (u m • u.symm 1)) := by rw [hu]
    _ = Mul.mul (α := R[Y, x]) (u m) (sheafSectionStalkScalar (A[Y]) x s e) := by
      rw [map_smul, map_smul]
      rfl

/-- If the cokernel of a section of a stalkwise trivial line is a closed direct image, then
both the kernel and the cokernel of multiplication by the section on any module are closed
direct images along the same immersion. -/
def ComplexAnalyticSectionSupportStatement : Prop :=
  ∀ {X Y : Over (Spec (.of ℂ))} (i : X ⟶ Y) [IsClosedImmersion i.left]
    {L : SheafOfModules.{0} (𝒪[Y])} (s : SheafOfModules.unit (𝒪[Y]) ⟶ L)
    (_e : ∀ x : complexPoints Y, ((St[Y, x]).obj L : Type) ≃ₗ[R[Y, x]] (R[Y, x] : Type)),
    (complexModulePushforward i).essImage (cokernel s) →
    ∀ F : SheafOfModules.{0} (𝒪[Y]),
      (complexModulePushforward i).essImage (kernel (sheafSectionMultiplication (A[Y]) s F)) ∧
      (complexModulePushforward i).essImage (cokernel (sheafSectionMultiplication (A[Y]) s F))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem complexAnalyticSectionSupport : ComplexAnalyticSectionSupportStatement := by
  intro X Y i hi L s e hs F
  let μ := sheafSectionMultiplication (A[Y]) s F
  let t (x : complexPoints Y) : R[Y, x] := sheafSectionStalkScalar (A[Y]) x s (e x)
  have hmul (U : Opens (complexPoints Y)) (a : (𝒪[Y]).obj.obj (op U))
      (ha : (complexHolomorphicRingMap i).hom.app (op U) a = 0)
      (x : complexPoints Y) (hx : x ∈ U) :
      ∃ b : R[Y, x], TopCat.Presheaf.germ (𝒪[Y]).obj U x hx a = b * t x :=
    eq_mul_stalkScalar_of_annihilates_sectionCokernel s x (e x) _
      (germ_annihilates_stalk_of_essImage i hs ha x hx)
  constructor
  · apply essImage_of_germ_annihilates_stalk i
    intro U a ha x hx m
    let T := St[Y, x]
    let j := T.map (kernel.ι μ)
    obtain ⟨b, hb⟩ := hmul U a ha x hx
    obtain ⟨e₀, e₁, h⟩ := sheafSectionMultiplicationStalk (A[Y]) x L F s (e x)
    have hcomp : j ≫ T.map μ = 0 := by rw [← T.map_comp, kernel.condition, T.map_zero]
    have hz : (T.map μ).hom (j.hom m) = 0 := CategoryTheory.congr_fun hcomp m
    have he := h (j.hom m)
    change e₁.hom.hom ((T.map μ).hom (j.hom m)) = t x • e₀.hom.hom (j.hom m) at he
    rw [hz, map_zero] at he
    apply (ModuleCat.mono_iff_injective j).mp (by dsimp [j]; infer_instance)
    apply (ModuleCat.mono_iff_injective e₀.hom).mp inferInstance
    change e₀.hom.hom (j.hom (_ • m)) = e₀.hom.hom (j.hom 0)
    rw [map_smul, map_smul, map_zero, map_zero, hb, mul_smul, ← he, smul_zero]
  · apply essImage_of_germ_annihilates_stalk i
    intro U a ha x hx m
    let T := St[Y, x]
    let q := T.map (cokernel.π μ)
    obtain ⟨b, hb⟩ := hmul U a ha x hx
    obtain ⟨e₀, e₁, h⟩ := sheafSectionMultiplicationStalk (A[Y]) x L F s (e x)
    obtain ⟨v, rfl⟩ := (epi_iff_surjective_stalkMap (cokernel.π μ)).mp inferInstance x m
    let w := e₀.inv.hom (e₁.hom.hom v)
    have hw : (T.map μ).hom w = t x • v := by
      apply (ModuleCat.mono_iff_injective e₁.hom).mp inferInstance
      change e₁.hom.hom ((T.map μ).hom w) = e₁.hom.hom (t x • v)
      rw [map_smul]
      have he := h w
      change e₁.hom.hom ((T.map μ).hom w) = t x • e₀.hom.hom w at he
      rw [he]
      congr 1
      exact CategoryTheory.congr_fun e₀.inv_hom_id (e₁.hom.hom v)
    have hcomp : T.map μ ≫ q = 0 := by rw [← T.map_comp, cokernel.condition, T.map_zero]
    have hz : q.hom ((T.map μ).hom w) = 0 := CategoryTheory.congr_fun hcomp w
    change TopCat.Presheaf.germ (𝒪[Y]).obj U x hx a • q.hom v = 0
    rw [hb, mul_smul, ← map_smul q.hom, ← hw, hz, smul_zero]

end Langlands.Cohomology.ArtinComparison
