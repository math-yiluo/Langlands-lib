import Langlands.BaseChange.Unitary.PrincipalSeriesLeviRestriction
import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalVector
import Langlands.BaseChange.Unitary.PrincipalSeriesInflation
import Langlands.Representation.Induction.CompactQuotientProof

/-! # Extension of principal series vectors from a Levi subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

universe u

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G}

variable (χ : B.UnramifiedCharacter) (hB : B.IsIwasawa)

theorem eval_borel_mul (f : B.principalSeries χ) (p : B.borel.P) (x : G) :
    B.eval χ f ((p : G) * x) = (sphericalCharacter χ (B.borel.projection p) : ℂ) * B.eval χ f x := by
  have h := B.eval_mul_covariant χ f (B.borel.decomposition p).1 (B.borel.decomposition p).2 x
  rw [B.borel.decomposition_val] at h
  exact h

include hB in
theorem eval_eq_of_level (f j : B.principalSeries χ)
    (he : ∀ x ∈ B.level.subgroup, B.eval χ f x = B.eval χ j x) : f = j := by
  apply B.principalSeries_ext
  intro x
  obtain ⟨k, hk, hp⟩ := hB.exists_mul_mem x
  have hx : x = ((⟨x * k, hp⟩ : B.borel.P) : G) * k⁻¹ := (mul_inv_cancel_right _ _).symm
  rw [hx, eval_borel_mul, eval_borel_mul, he _ (inv_mem hk)]

/-- The section with prescribed double coset values on the level. -/
def levelSection (J : OpenSubgroup G) (hJ : J ≤ B.level.openSubgroup)
    (F : DoubleCoset.Quotient (B.borel.P : Set G) (J.toSubgroup : Set G) → ℂ) :
    B.principalSeries χ :=
  B.principalSeriesFunction χ (fun x => B.eval χ (hB.sphericalVector χ) x *
    F (DoubleCoset.mk B.borel.P J.toSubgroup x))
    (by
      intro u m x
      have he := DoubleCoset.mk_mem_mul (K := J.toSubgroup) (B.borel.combine u m) x
      rw [B.borel.combine_val] at he
      rw [B.eval_mul_covariant, he, mul_assoc])
    J (by
      intro k hk x
      have hw : B.eval χ (hB.sphericalVector χ) (x * k) = B.eval χ (hB.sphericalVector χ) x :=
        congrArg (fun f => B.eval χ f x) ((hB.isStandardSphericalVector_sphericalVector χ).1
          ⟨k, hJ hk⟩)
      rw [hw, DoubleCoset.mk_mul_mem (H := B.borel.P) (⟨k, hk⟩ : J.toSubgroup)])

theorem eval_levelSection (J : OpenSubgroup G) (hJ : J ≤ B.level.openSubgroup)
    (F : DoubleCoset.Quotient (B.borel.P : Set G) (J.toSubgroup : Set G) → ℂ)
    (x : G) (hx : x ∈ B.level.subgroup) :
    B.eval χ (levelSection χ hB J hJ F) x = F (DoubleCoset.mk B.borel.P J.toSubgroup x) := by
  change B.eval χ (hB.sphericalVector χ) x * _ = _
  have he := hB.eval_sphericalVector_mul_borel χ 1 hx
  simp only [OneMemClass.coe_one, one_mul, map_one, Units.val_one] at he
  rw [he, one_mul]

namespace BorelEmbedding

variable (e : BL.BorelEmbedding B) (hL : BL.IsIwasawa)
  (hP : ∀ x, e.hom x ∈ B.borel.P → x ∈ BL.borel.P)

include hP hL in
theorem exists_level_extension [T2Space G] (f : BL.principalSeries (e.character χ)) :
    ∃ J : OpenSubgroup G, J ≤ B.level.openSubgroup ∧
      Function.FactorsThrough (fun x : BL.level.subgroup => BL.eval _ f x)
        (fun x => DoubleCoset.mk B.borel.P J.toSubgroup (e.hom x)) := by
  let K := BL.level.subgroup
  let C := B.borel.P ⊓ B.level.subgroup
  let A := K × C × K
  have hK : IsCompact (K : Set L) := BL.level.isCompact
  have hC : IsCompact (C : Set G) := B.level.isCompact.inter_left B.borel.closed_P
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let b : A → G := fun z => (e.hom z.1)⁻¹ * (z.2.1 : G)⁻¹ * e.hom z.2.2
  have hb : Continuous b := by
    have ht := e.continuous_hom
    unfold b
    exact ((ht.comp (continuous_subtype_val.comp continuous_fst)).inv.mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inv).mul
      (ht.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  let v : K → ℂ := fun x => BL.eval _ f x
  have hv : IsLocallyConstant v := by
    have he : IsLocallyConstant (BL.eval _ f) := Induction.eval_isLocallyConstant _ _ f
    exact he.comp_continuous continuous_subtype_val
  let D := {z : A | v z.1 ≠ v z.2.2}
  have hD : IsCompact D := by
    have hc : IsLocallyConstant (fun z : A => v z.1 = v z.2.2) :=
      (hv.comp_continuous continuous_fst).comp₂
        (hv.comp_continuous (continuous_snd.comp continuous_snd)) Eq
    have he : D = ((fun z : A => v z.1 = v z.2.2) ⁻¹' {True})ᶜ := by ext; simp [D]
    rw [he]
    exact (hc.isOpen_fiber True).isClosed_compl.isCompact
  have hn : (1 : G) ∉ b '' D := by
    rintro ⟨⟨x,p,y⟩, hxy, he⟩
    change (e.hom x)⁻¹ * (p : G)⁻¹ * e.hom y = 1 at he
    have hy : e.hom (y.val * x.val⁻¹) = p.val := by
      rw [map_mul, map_inv, show e.hom y = (p : G) * e.hom x from by
        rw [← mul_inv_rev, inv_mul_eq_one] at he
        exact he.symm, mul_inv_cancel_right]
    have hp := hP (y.val * x.val⁻¹) (by rw [hy]; exact p.property.1)
    let t : BL.borel.P := ⟨y.val * x.val⁻¹, hp⟩
    have ht : (t : L) ∈ BL.level.subgroup := mul_mem y.property (inv_mem x.property)
    have h := eval_borel_mul (e.character χ) f t x
    rw [sphericalCharacter_eq_one _ (hL.projection_mem t ht), Units.val_one, one_mul,
      show (t : L) * x = y.val by exact inv_mul_cancel_right _ _] at h
    exact hxy h.symm
  obtain ⟨J, hJ⟩ := NonarchimedeanGroup.is_nonarchimedean _
    ((hD.image hb).isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨J ⊓ B.level.openSubgroup, inf_le_right, ?_⟩
  intro x y he
  obtain ⟨p, hp, k, hk, hy⟩ := DoubleCoset.eq.mp he
  have hpK : p ∈ B.level.subgroup := by
    rw [show p = e.hom y * k⁻¹ * (e.hom x)⁻¹ by rw [hy]; group]
    exact mul_mem (mul_mem (e.map_level _ y.property) (inv_mem hk.2))
      (inv_mem (e.map_level _ x.property))
  by_contra hn'
  apply hJ hk.1
  refine ⟨(x, ⟨p, hp, hpK⟩, y), hn', ?_⟩
  change (e.hom x)⁻¹ * p⁻¹ * e.hom y = k
  rw [hy]
  group

include hP hL hB in
theorem restrictIntertwining_surjective [T2Space G] :
    Function.Surjective (e.restrictIntertwining χ) := by
  intro f
  obtain ⟨J, hJ, h⟩ := e.exists_level_extension χ hL hP f
  refine ⟨levelSection χ hB J hJ (Function.extend (fun x : BL.level.subgroup => DoubleCoset.mk B.borel.P J.toSubgroup (e.hom x)) (fun x => BL.eval _ f x) (fun _ => 0)), ?_⟩
  apply eval_eq_of_level _ hL
  intro x hx
  rw [eval_restrictIntertwining, eval_levelSection _ _ _ _ _ _ (e.map_level x hx)]
  exact h.extend_apply (fun _ => 0) ⟨x, hx⟩

end BorelEmbedding
end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
