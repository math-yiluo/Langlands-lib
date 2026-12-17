import Langlands.Endoscopy.LocalDuality.PinnedCentre
import Langlands.Endoscopy.LocalDuality.TorusRestrictionProof
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The fixed characters of the coroot quotient in pinned coordinates -/

namespace Langlands.Endoscopy.LocalDuality

open Nonstandard Ngo Multiplicative Representation

section Comparison

variable {Γ : Type*} [Group Γ] (D : BasedDatum.{0,0,0}) (s : Γ →* basedAutomorphisms D.datum D.base)

/-- The dual torus inclusion detects invariance of central sections. -/
theorem pinnedSectionCriterion : PinnedSectionCriterion D s := by
  intro z
  simp only [dualCentreSections_val, dualPointAction_section, (dualSection_injective D).eq_iff]
  exact ⟨fun h => h.2, fun h => ⟨z.property, h⟩⟩

variable {ρ : Representation ℤ Γ D.Y}

/-- On the coroot annihilator the Weyl correction to the ordinary action
has no effect on the fixed point condition. -/
theorem mem_pinnedFixedCentre_iff (a : Γ →* D.datum.Aut)
    (hw : ∀ σ, ∃ w : D.datum.weylGroup, w.val * a σ = (s σ).val)
    (ha : ∀ σ, (a σ).coweightMap = ρ σ⁻¹) (κ : DualTorus D) :
    κ ∈ pinnedFixedCentre D s ↔ κ ∈ dualCentre D ∧ κ ∈ fixedDual ρ := by
  refine and_congr_right fun hκ => ?_
  have h (σ : Γ) : dualAction D (s σ).val κ = κ ↔ dualAction D (a σ) κ = κ := by
    obtain ⟨w, hwσ⟩ := hw σ
    rw [← hwσ, map_mul, MulAut.mul_apply]
    have he : dualAction D w.val κ = κ := dualAction_weyl_dualCentre D w ⟨κ, hκ⟩
    exact ⟨fun h => (dualAction D w.val).injective (h.trans he.symm),
      fun h => (congrArg (dualAction D w.val) h).trans he⟩
  constructor
  · intro hfix σ y
    have he := DFunLike.congr_fun ((h σ⁻¹).mp (hfix σ⁻¹)) (ofAdd y)
    change κ (ofAdd ((a σ⁻¹).coweightMap y)) = κ (ofAdd y) at he
    rwa [ha, inv_inv] at he
  · intro hfix σ
    apply (h σ).mpr
    apply MonoidHom.ext
    intro y
    change κ (ofAdd ((a σ).coweightMap y.toAdd)) = κ (ofAdd y.toAdd)
    rw [ha, hfix]

variable {M : Type*} [AddCommGroup M] {τ : Representation ℤ Γ M}

/-- A fixed character annihilating the coroots descends to the quotient
and remains fixed there. -/
private theorem exists_fixedDual_lift (f : IntertwiningMap ρ τ) (hf : Function.Surjective f)
    (hk : LinearMap.ker f.toLinearMap = D.datum.corootSpan ℤ)
    (κ : DualTorus D) (hκ : κ ∈ dualCentre D) (hi : κ ∈ fixedDual ρ) :
    ∃ χ : fixedDual τ, (fixedDualPullback f χ).val = κ := by
  let g : D.Y →ₗ[ℤ] Additive ℂˣ := κ.toAdditiveRight.toIntLinearMap
  have hg : LinearMap.ker f.toLinearMap ≤ LinearMap.ker g := by
    rw [hk]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact congrArg Additive.ofMul (hκ i)
  let l : M →ₗ[ℤ] Additive ℂˣ := f.toLinearMap.liftOfSurjective hf ⟨g, hg⟩
  let χ := l.toAddMonoidHom.toMultiplicativeLeft
  have hχ (y : D.Y) : χ (ofAdd (f y)) = κ (ofAdd y) :=
    congrArg Additive.toMul (LinearMap.equivOfSurjective_apply hf hg (m := y))
  have hfix : χ ∈ fixedDual τ := by
    intro σ x
    obtain ⟨y, rfl⟩ := hf x
    rw [← f.isIntertwining, hχ, hχ, hi]
  exact ⟨⟨χ, hfix⟩, MonoidHom.ext fun y => hχ y.toAdd⟩

/-- A bicontinuous comparison induces a unique isomorphism on components. -/
private theorem existsUnique_pinnedComponents (e : fixedDual τ ≃* pinnedFixedCentre D s)
    (he : Continuous e) (hi : Continuous e.symm) :
    ∃! p : Components τ ≃* PinnedComponents D s,
      ∀ κ, p (component τ κ) = pinnedComponent D s (e κ) := by
  have h : (Subgroup.connectedComponentOfOne (fixedDual τ)).map e =
      Subgroup.connectedComponentOfOne (pinnedFixedCentre D s) := by
    apply le_antisymm
    · rintro _ ⟨κ, hκ, rfl⟩
      have hm := he.mapsTo_connectedComponent 1 hκ
      rw [map_one] at hm
      exact hm
    · intro z hz
      have hm := hi.mapsTo_connectedComponent 1 hz
      rw [map_one] at hm
      exact ⟨e.symm z, hm, e.apply_symm_apply z⟩
  refine ⟨QuotientGroup.congr _ _ e h, fun _ => rfl, ?_⟩
  intro p hp
  apply MulEquiv.ext
  intro c
  obtain ⟨κ, rfl⟩ := (show Function.Surjective (component τ) from QuotientGroup.mk'_surjective _) c
  exact hp κ

/-- Pullback along an equivariant presentation with kernel the integral coroot
span identifies the fixed dual with the pinned fixed centre, when the based
action is obtained by Weyl correction. -/
theorem isPinnedComparison_of_surjective (a : Γ →* D.datum.Aut)
    (hw : ∀ σ, ∃ w : D.datum.weylGroup, w.val * a σ = (s σ).val)
    (ha : ∀ σ, (a σ).coweightMap = ρ σ⁻¹)
    (f : IntertwiningMap ρ τ) (hf : Function.Surjective f)
    (hk : LinearMap.ker f.toLinearMap = D.datum.corootSpan ℤ) :
    IsPinnedComparison D s τ (fun κ => (fixedDualPullback f κ).val) := by
  have hmem := mem_pinnedFixedCentre_iff D s a hw ha
  have hz (i : D.I) : f (D.datum.coroot i) = 0 := by
    change f.toLinearMap (D.datum.coroot i) = 0
    rw [← LinearMap.mem_ker, hk]
    exact (D.datum.corootSpanMem ℤ i).property
  let r : fixedDual τ →* pinnedFixedCentre D s :=
    { toFun := fun χ => ⟨(fixedDualPullback f χ).val, (hmem _).mpr
        ⟨fun i => by
          change χ.val (ofAdd (f (D.datum.coroot i))) = 1
          rw [hz, ofAdd_zero, map_one], (fixedDualPullback f χ).property⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hr : Function.Bijective r := by
    constructor
    · intro χ ψ h
      have hv := congrArg Subtype.val h
      exact fixedDualPullback_injective f hf (Subtype.ext hv)
    · intro z
      obtain ⟨hc, hi⟩ := (hmem _).mp z.property
      obtain ⟨χ, hχ⟩ := exists_fixedDual_lift D f hf hk z.val hc hi
      exact ⟨χ, Subtype.ext hχ⟩
  let e := MulEquiv.ofBijective r hr
  have he : Continuous e := by
    apply (continuous_induced_rng (f := pinnedCoordinates D s)).mpr
    exact (show Continuous (coordinates ρ) from continuous_induced_dom).comp
      (continuous_fixedDualPullback f)
  have hi : Continuous e.symm := by
    apply (continuous_induced_rng (f := coordinates τ)).mpr
    refine continuous_pi fun x => ?_
    obtain ⟨y, rfl⟩ := hf x
    have hy : Continuous (fun z => pinnedCoordinates D s z y) :=
      (continuous_apply y).comp (show Continuous (pinnedCoordinates D s) from continuous_induced_dom)
    apply hy.congr
    intro z
    change pinnedCoordinates D s z y = pinnedCoordinates D s (e (e.symm z)) y
    rw [e.apply_symm_apply]
  refine ⟨pinnedSectionCriterion D s, e,
    ⟨fun _ => rfl, he, hi, existsUnique_pinnedComponents D s e he hi⟩, ?_⟩
  intro e' he'
  exact MulEquiv.ext fun χ => Subtype.ext (he'.1 χ)

end Comparison

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

set_option maxHeartbeats 1000000 in
/-- The maximal torus presentation realizes fixed dual characters as the
fixed centre for the pinning's star action, compatibly with components. -/
theorem pinnedCentre : PinnedCentreStatement := by
  intro hfund hquot F K _ _ _ _ G hG
  have := hG.isAffineHom
  have := hG.smooth
  intro d hT hmax
  obtain ⟨hs, hk⟩ := hquot hfund F K d.torus hT G hG d.inclusion hmax
  exact isPinnedComparison_of_surjective (pinningDatum d) (pinningStar d)
    (ρ := torusAction F K d.torus) (τ := fundamentalGroupGalois F G K hG)
    d.galoisAction d.exists_weyl_mul_galoisAction_eq_starAction (fun _ => rfl)
    (torusFundamentalMap F K d.torus hT G hG d.inclusion) hs (hk d.rootDatum d.isRootDatum)

end Langlands.Endoscopy.LocalDuality
