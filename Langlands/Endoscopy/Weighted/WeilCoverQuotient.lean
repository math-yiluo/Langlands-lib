import Langlands.Endoscopy.Weighted.PinningCoverExtension

/-! # Quotient of the dual group for a covering Levi -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeilTorus
open Principal LocalDuality
set_option maxHeartbeats 900000

variable {W U V V₁ L M₁ : Type} [Group W] [CommGroup U] [CommGroup V] [CommGroup V₁]
  [Group L] [Group M₁] [MulDistribMulAction W L] [MulDistribMulAction W M₁]
  {D : TorusComplex W U V} {D₁ : TorusComplex W U V₁}
  {ρ₁ : L →* M₁} (Z : WeilTorus D₁ ρ₁) (e : D₁.Map D)

/-- The subgroup removed from the larger group is exactly the image in
its torus of the kernel of restriction. -/
def removed : Subgroup M₁ := e.f₁.ker.map Z.ad

structure CoverQuotient (Z : WeilTorus D₁ ρ₁) (e : D₁.Map D) where
  M : Type
  [group : Group M]
  [act : MulDistribMulAction W M]
  ρ : L →* M
  comparison : Z.CoverProjection e ρ
  onto : Function.Surjective comparison.ψ
  kernel : comparison.ψ.ker = Z.removed e

attribute [instance] CoverQuotient.group CoverQuotient.act

namespace CoverQuotient

section
variable [hn : (Z.removed e).Normal]

include hn in
/-- The Weil action is given on the torus up to conjugation. Normality
therefore suffices to descend it. -/
theorem stable (w : W) (x : M₁) (hx : x ∈ Z.removed e) : w • x ∈ Z.removed e := by
  obtain ⟨v,hv,rfl⟩ := hx
  have h : Z.ad (D₁.act₁ w v) ∈ Z.removed e := by
    refine ⟨_,?_,rfl⟩
    change e.f₁ (D₁.act₁ w v) = 1
    change e.f₁ v = 1 at hv
    rw [e.eq₁,hv,map_one]
  rw [Z.action_ad] at h
  have k := hn.conj_mem _ h (ρ₁ (Z.p w))⁻¹
  simpa only [inv_inv,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc (w • Z.ad v),mul_one] using k

@[instance_reducible] def quotientAction : MulDistribMulAction W (M₁ ⧸ Z.removed e) := by
  let N := Z.removed e
  let a (w : W) := QuotientGroup.map N N (MulDistribMulAction.toMonoidHom M₁ w)
    (fun {x} hx => stable Z e w x hx)
  exact {
    smul := fun w x => a w x
    smul_one := fun w => map_one (a w)
    smul_mul := fun w => map_mul (a w)
    one_smul := by
      intro x
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
      exact congrArg (QuotientGroup.mk' N) (one_smul W y)
    mul_smul := by
      intro w w' x
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
      exact congrArg (QuotientGroup.mk' N) (mul_smul w w' y) }

local notation "q" => QuotientGroup.mk' (Z.removed e)

private theorem ker_eq : ((q).comp Z.ad).ker = e.f₁.ker := by
  ext v
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨u,hu,he⟩
    exact Z.ad_injective he ▸ hu
  · exact fun hv => ⟨v,hv,rfl⟩

variable (ho : Function.Surjective e.f₁)

def torus (ho : Function.Surjective e.f₁) : V →* (M₁ ⧸ Z.removed e) :=
  e.f₁.liftOfRightInverseAux (Function.surjInv ho) (Function.rightInverse_surjInv ho)
    ((q).comp Z.ad) (ker_eq Z e).ge

theorem torus_apply (v : V₁) : torus Z e ho (e.f₁ v) = q (Z.ad v) :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

theorem torus_injective : Function.Injective (torus Z e ho) := by
  apply (injective_iff_map_eq_one _).mpr
  intro v hv
  obtain ⟨u,rfl⟩ := ho v
  rw [torus_apply] at hv
  exact MonoidHom.mem_ker.mp ((ker_eq Z e).le (show u ∈ ((q).comp Z.ad).ker from hv))

/-- The lifts of the Weil elements stay in the original group. Only
the group receiving the adjoint coordinates is quotiented. -/
def ofNormal (hs : ∀ a, e.f₀ a = a) (ho : Function.Surjective e.f₁)
    (ht : (Z.removed e).map Z.θ.toMonoidHom = Z.removed e) : CoverQuotient Z e :=
  letI := quotientAction Z e
  { M := M₁ ⧸ Z.removed e
    ρ := (q).comp ρ₁
    comparison := {
      same := hs
      onto := ho
      ψ := q
      proj := fun _ => rfl
      equiv := fun _ _ => rfl
      θ := QuotientGroup.congr _ _ Z.θ ht
      twist := fun _ => rfl
      ad := torus Z e ho
      inj := torus_injective Z e ho
      torus := torus_apply Z e ho }
    onto := QuotientGroup.mk'_surjective _
    kernel := QuotientGroup.ker_mk' _ }

end

/-- On a central kernel it suffices to check that the two torus twists
intertwine restriction and the larger twist acts as specified. -/
def ofCentral (hs : ∀ a, e.f₀ a = a) (ho : Function.Surjective e.f₁)
    (hc : ∀ v, e.f₁ v = 1 → Z.ad v ∈ Subgroup.center M₁)
    (β₁ : MulAut V₁) (β : MulAut V) (ht : ∀ v, Z.θ (Z.ad v) = Z.ad (β₁ v))
    (he : ∀ v, e.f₁ (β₁ v) = β (e.f₁ v)) : CoverQuotient Z e := by
  have h : Z.removed e ≤ Subgroup.center M₁ := by
    rintro _ ⟨v,hv,rfl⟩
    exact hc v hv
  letI := (Z.removed e).normal_of_le_center h
  apply ofNormal Z e hs ho
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨β₁ v,?_,(ht v).symm⟩
    change e.f₁ (β₁ v) = 1
    change e.f₁ v = 1 at hv
    rw [he,hv,map_one]
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨_,⟨β₁.symm v,?_,rfl⟩,?_⟩
    · change e.f₁ (β₁.symm v) = 1
      apply β.injective
      rw [← he,MulEquiv.apply_symm_apply,map_one]
      exact hv
    · exact (ht _).trans (congrArg Z.ad (β₁.apply_symm_apply v))

end CoverQuotient
end Langlands.Endoscopy.Weighted.WeilTorus
