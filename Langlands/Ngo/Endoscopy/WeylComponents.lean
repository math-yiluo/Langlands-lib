import Langlands.Ngo.Endoscopy.KappaWeylProof
import Langlands.Ngo.Endoscopy.NormalizerProof
import Langlands.Ngo.Endoscopy.NeutralConjugation

/-! # The Weyl stabilizer and the full component quotient -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard SemidirectProduct

section Projection

variable (D : BasedDatum) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base)

/-- Project the stabilizer onto its complement preserving the chosen base. -/
def kappaWeylProjection : kappaStabilizer D κ →* KappaPi0 D κ b :=
  rightHom.comp (MulEquiv.ofBijective (kappaProduct D κ b)
    (kappaProduct_bijective D κ b)).symm.toMonoidHom

theorem kappaWeylProjection_product (z) :
    kappaWeylProjection D κ b (kappaProduct D κ b z) = z.right := by
  let e := MulEquiv.ofBijective (kappaProduct D κ b) (kappaProduct_bijective D κ b)
  change (e.symm (e z)).right = z.right
  rw [e.symm_apply_apply]

theorem kappaWeylProjection_section (p : KappaPi0 D κ b) :
    kappaWeylProjection D κ b p.val = p := by
  have h := kappaWeylProjection_product D κ b (inr p)
  rw [kappaProduct, lift_inr] at h
  exact h

theorem kappaWeylProjection_ker :
    (kappaWeylProjection D κ b).ker = (kappaWeylLift D κ).range := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := (kappaProduct_bijective D κ b).2 g
    rw [kappaWeylProjection_product] at h
    refine ⟨z.left, ?_⟩
    change _ = kappaWeylLift D κ z.left * z.right.val
    rw [h, Subgroup.coe_one, mul_one]
  · rintro ⟨u, rfl⟩
    have h := kappaWeylProjection_product D κ b (inl u)
    rw [kappaProduct, lift_inl] at h
    exact h

end Projection

variable {D : BasedDatum.{0,0,0}} {κ : DualTorus D} {b : (kappaRootDatum D κ).Base}
  {i : complexDual (kappaDatum D κ b) ⟶ complexDual D}
  {q : extendedNormalizer D →* ExtendedWeyl D}
  {π : extendedCentralizer D κ →* KappaPi0 D κ b}

private theorem normalizes_of_torus_action (g : ExtendedDual D) (f : MulAut (DualTorus D))
    (h : ∀ t, g * extendedSection D t * g⁻¹ = extendedSection D (f t)) :
    g ∈ extendedNormalizer D := by
  rw [extendedNormalizer, Subgroup.mem_normalizer_iff_conj_image_eq]
  ext y
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨f t, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := f.surjective t
    exact ⟨_, ⟨s, rfl⟩, h s⟩

private theorem dualAction_inl (E : BasedDatum.{0,0,0}) (v : E.datum.weylGroup)
    (t : DualTorus E) (y : Multiplicative E.Y) :
    dualAction E (extendedAut E (inl v)) t y =
      t (Multiplicative.ofAdd (v.val.coweightEquiv y.toAdd)) := by
  rw [extendedAut, lift_inl]
  rfl

private theorem lift_connected (E : BasedDatum.{0,0,0}) (v : E.datum.weylGroup) :
    ∃ x : DualPoints E, ∀ t : DualTorus E,
      x * dualSection E t * x⁻¹ = dualSection E (dualAction E (extendedAut E (inl v)) t) := by
  obtain ⟨r, hr⟩ := dualNormalizer E
  obtain ⟨a, ha⟩ := hr.1 (inl v)
  have he : a.val = inl a.val.left :=
    SemidirectProduct.ext rfl ((hr.2.2.1 a).symm.trans (congrArg SemidirectProduct.right ha))
  refine ⟨a.val.left, fun t => ?_⟩
  apply inl_injective (φ := dualPointAction E)
  rw [map_mul, map_mul, map_inv]
  have ht := hr.2.2.2 a t
  rw [ha, he] at ht
  exact ht

private theorem dualAction_inclusion (u : (kappaRootDatum D κ).weylGroup) (t : DualTorus D) :
    dualAction (kappaDatum D κ b) (extendedAut (kappaDatum D κ b) (inl u)) t =
      dualAction D (extendedAut D (inl (kappaWeyl D κ u))) t := by
  apply MonoidHom.ext
  intro y
  refine (dualAction_inl (kappaDatum D κ b) u t y).trans
    (Eq.trans ?_ (dualAction_inl D (kappaWeyl D κ u) t y).symm)
  rw [kappaWeyl, weylInclusion_coweight]
  rfl

/-- A Weyl element of the neutral centralizer lifts inside that component,
with the required ambient normalizer class. -/
theorem IsDualNeutralEmbedding.lift_weyl (hi : IsDualNeutralEmbedding D κ b i)
    (hq : IsDualWeylQuotient D q) (u : (kappaRootDatum D κ).weylGroup) :
    ∃ m : extendedNormalizer D, m.val ∈ (dualNeutralPoints D κ b i).range ∧
      q m = inl (kappaWeyl D κ u) := by
  let H := kappaDatum D κ b
  obtain ⟨x, hx⟩ := lift_connected H u
  let g := dualNeutralPoints D κ b i x
  let w : ExtendedWeyl D := inl (kappaWeyl D κ u)
  have hg (t : DualTorus D) :
      g * extendedSection D t * g⁻¹ = extendedSection D (dualAction D (extendedAut D w) t) := by
    have ht := congrArg (dualNeutralPoints D κ b i) (hx t)
    rw [map_mul, map_mul, map_inv] at ht
    rw [← hi.on_torus t, ← hi.on_torus (dualAction D _ t)]
    exact ht.trans (congrArg (fun s => dualNeutralPoints D κ b i (dualSection H s))
      (dualAction_inclusion (b := b) u t))
  let m : extendedNormalizer D := ⟨g, normalizes_of_torus_action g _ hg⟩
  refine ⟨m, ⟨x, rfl⟩, ?_⟩
  have hrw : (q m).right = w.right := hq.2.2.1 m
  have haw : extendedAut D (q m) = extendedAut D w :=
    DualNormalizer.action_faithful D (fun t =>
      extendedSection_injective D ((hq.2.2.2 m t).symm.trans (hg t)))
  rw [extendedAut_apply, extendedAut_apply, hrw] at haw
  exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel haw)) hrw

/-- On the whole normalizer in the centralizer, the component map agrees
with the projection of the extended Weyl stabilizer. -/
theorem IsDualComponentQuotient.on_normalizer (hπ : IsDualComponentQuotient D κ b i q π)
    (hi : IsDualNeutralEmbedding D κ b i) (hq : IsDualWeylQuotient D q)
    (n : extendedNormalizer D) (hn : n.val ∈ extendedCentralizer D κ) :
    π ⟨n.val, hn⟩ = kappaWeylProjection D κ b ⟨q n, (hq.mem_centralizer κ n).mp hn⟩ := by
  obtain ⟨z, hz⟩ := (kappaProduct_bijective D κ b).2 ⟨q n, (hq.mem_centralizer κ n).mp hn⟩
  rw [← hz, kappaWeylProjection_product]
  have hqn : (kappaProduct D κ b z).val = q n := congrArg Subtype.val hz
  rw [kappaProduct_apply] at hqn
  obtain ⟨m, ⟨x, hx⟩, hm⟩ := hi.lift_weyl hq z.left
  have hmc : m.val ∈ extendedCentralizer D κ := hx ▸ hi.mem_centralizer x
  let c : extendedCentralizer D κ := ⟨m.val, hmc⟩
  have hc : π c = 1 := by
    rw [← MonoidHom.mem_ker, hπ.1]
    exact ⟨x, hx⟩
  have he : q (m⁻¹ * n) = kappaTheta D κ b z.right := by
    rw [map_mul, map_inv, hm, ← hqn, inv_mul_cancel_left]
  have hp : π (c⁻¹ * ⟨n.val, hn⟩) = z.right :=
    hπ.2 (m⁻¹ * n) (mul_mem (inv_mem hmc) hn) z.right he
  rwa [map_mul, map_inv, hc, inv_one, one_mul] at hp

/-- Among elements of the normalizer fixing `κ`, the neutral component
is detected by the smaller Weyl group. -/
theorem IsDualComponentQuotient.neutral_iff (hπ : IsDualComponentQuotient D κ b i q π)
    (hi : IsDualNeutralEmbedding D κ b i) (hq : IsDualWeylQuotient D q)
    (n : extendedNormalizer D) (hn : n.val ∈ extendedCentralizer D κ) :
    n.val ∈ (dualNeutralPoints D κ b i).range ↔
      ∃ u, inl (kappaWeyl D κ u) = q n := by
  change (⟨n.val, hn⟩ : extendedCentralizer D κ) ∈ dualNeutralSubgroup D κ b i ↔ _
  rw [← hπ.1, MonoidHom.mem_ker, hπ.on_normalizer hi hq n hn, ← MonoidHom.mem_ker,
    kappaWeylProjection_ker]
  exact ⟨fun ⟨u, h⟩ => ⟨u, congrArg Subtype.val h⟩, fun ⟨u, h⟩ => ⟨u, Subtype.ext h⟩⟩

end Langlands.Ngo
