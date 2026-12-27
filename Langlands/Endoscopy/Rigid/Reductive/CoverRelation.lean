import Langlands.Endoscopy.Rigid.Reductive.CoverProjection
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.Endoscopy.Rigid.QuotientMapSurjective

/-! # Abelianization through a central projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.Reductive

open GroupScheme TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {P G A S Z : GroupScheme (Spec (CommRingCat.of F))}
  {r : P ⟶ G} {f : P ⟶ S} {p : A ⟶ G} {j : A ⟶ P} {z : Z ⟶ P} {t : Z ⟶ G}
  {W : UExtension F K}

local notation "𝔸" => CommAlgCat.of F K
local notation "Pts" G:max => affinePoints G 𝔸
local notation "pt(" f ")" => affinePointsTarget _ f 𝔸
local notation "Γ" => K ≃ₐ[F] K
local notation "RC(" G "," z ")" => RigidCocycle W (Pts G) (pointSubgroup K z)

private theorem align (hP : IsConnectedReductive P) (hz : IsCentral z)
    (hr : Function.Surjective pt(r)) (h : z ≫ r = 𝟙 Z ≫ t)
    (x : SchemeRigidH1 W z) (y : RC(G,t))
    (he : schemeMap W z t r (𝟙 Z) h x = RigidH1.mk W y) :
    ∃ c : RC(P,z), RigidH1.mk W c = x ∧ ∀ w, pt(r) (c.val.val w) = y.val.val w := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨g, hg⟩ := Quotient.exact he
  obtain ⟨u, rfl⟩ := hr g
  let b : Cocycle W.carrier (Pts P) := ⟨fun w => u⁻¹ * a.val.val w * w • u, by
    intro v w
    simp only [a.val.property, smul_mul', smul_inv', mul_smul]
    group⟩
  have hb : IsRigidCocycle W _ (pointSubgroup K z) b := by
    obtain ⟨hl, φ, hφ, hm, hu⟩ := a.property
    refine ⟨?_, φ, hφ, hm, fun x => ?_⟩
    · exact ((hl.comp (fun x => u⁻¹ * x)).mul
        ((AnisotropicTorusH2.isLocallyConstant_smul F K hP u).comp_continuous W.continuous_proj))
    · change u⁻¹ * a.val.val (W.incl x) * (W.incl x) • u = φ x
      rw [hu, W.smul_def, W.proj_incl, one_smul, mul_assoc,
        ← Subgroup.mem_center_iff.mp (pointSubgroup_le_center hz (hm x)) u, inv_mul_cancel_left]
  refine ⟨⟨b, hb⟩, ?_, fun w => ?_⟩
  · symm
    apply Quotient.sound
    exact ⟨u, fun _ => rfl⟩
  change pt(r) (u⁻¹ * a.val.val w * w • u) = _
  rw [map_mul, map_mul, map_inv, W.smul_def, affinePointsTarget_smul]
  exact (hg w).symm

namespace IsCoverProjection

variable (H : IsCoverProjection K r f p j)

include H in
private theorem difference [Mono (z ≫ f).hom.hom]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hW : W.IsCanonical inv)
    (hz : IsCentral z) (a b : RC(P,z)) (he : ∀ w, pt(f) (a.val.val w) = pt(f) (b.val.val w)) :
    ∃ y : Γ → Pts A, IsLocallyConstant y ∧
      ∀ w, pt(j) (y (W.proj w)) = b.val.val w * (a.val.val w)⁻¹ := by
  obtain ⟨s, _, hs, hps, -, -⟩ := id hW
  have hu (x) : a.val.val (W.incl x) = b.val.val (W.incl x) := by
    obtain ⟨v, hv⟩ := restrictCocycle_mem W a x
    obtain ⟨u, hu⟩ := restrictCocycle_mem W b x
    change pt(z) v = a.val.val (W.incl x) at hv
    change pt(z) u = b.val.val (W.incl x) at hu
    rw [← hv, ← hu]
    apply congrArg pt(z)
    apply QuotientMap.affinePointsTarget_injective (K := K) (z ≫ f)
    change v ≫ (z ≫ f).hom.hom = u ≫ (z ≫ f).hom.hom
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    change pt(f) (pt(z) v) = pt(f) (pt(z) u)
    rw [hv, hu, he]
  let d (w : W.carrier) := b.val.val w * (a.val.val w)⁻¹
  have hd (w) : ∃ t, pt(j) t = d w := by
    apply (H.ker _).mp
    dsimp only [d]
    rw [map_mul, map_inv, he, mul_inv_cancel]
  choose y hy using fun σ => hd (s σ)
  refine ⟨y, ?_, fun w => ?_⟩
  · apply IsLocallyConstant.desc _ pt(j) _ H.inj
    rw [show pt(j) ∘ y = d ∘ s from funext hy]
    exact (b.property.1.mul a.property.1.inv).comp_continuous hs
  · have hk : s (W.proj w) * w⁻¹ ∈ W.incl.range := by
      rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hps, mul_inv_cancel]
    obtain ⟨x, hx⟩ := hk
    have hw : s (W.proj w) = W.incl x * w := by rw [hx, inv_mul_cancel_right]
    have hc := Subgroup.mem_center_iff.mp (pointSubgroup_le_center hz (restrictCocycle_mem W b x))
    rw [hy, hw]
    dsimp only [d]
    rw [b.val.property, a.val.property, W.smul_def, W.smul_def, W.proj_incl, one_smul, one_smul,
      hu, mul_inv_rev]
    change (restrictCocycle W b x * _) * (_ * (restrictCocycle W b x)⁻¹) = _
    rw [← hc]
    have ht := hc ((a.val.val w)⁻¹)
    rw [mul_assoc, ← mul_assoc (restrictCocycle W b x), ← ht, mul_inv_cancel_right]

private theorem project (h : z ≫ r = 𝟙 Z ≫ t) (a : RC(P,z)) :
    ∃ b : RC(G,t), RigidH1.mk W b = schemeMap W z t r (𝟙 Z) h (RigidH1.mk W a) ∧
      ∀ w, b.val.val w = pt(r) (a.val.val w) := by
  unfold schemeMap RigidH1.map RigidH1.mk
  rw [Quotient.lift_mk]
  exact ⟨_, rfl, fun _ => rfl⟩

private theorem project_eq (h : z ≫ r = 𝟙 Z ≫ t) (a : RC(P,z)) (b : RC(G,t))
    (he : ∀ w, pt(r) (a.val.val w) = b.val.val w) :
    schemeMap W z t r (𝟙 Z) h (RigidH1.mk W a) = RigidH1.mk W b := by
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (Subtype.ext (funext he))

include H in
/-- Lifts with the same cocenter class define equal abelianized classes downstairs. -/
theorem ab_eq [Mono (z ≫ f).hom.hom]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hW : W.IsCanonical inv)
    (hP : IsConnectedReductive P) (hz : IsCentral z) (hf : Function.Surjective pt(f))
    (h : z ≫ r = 𝟙 Z ≫ t) (x y : SchemeRigidH1 W z)
    (he : schemeMap W z (z ≫ f) f (𝟙 Z) (Category.id_comp _).symm x =
      schemeMap W z (z ≫ f) f (𝟙 Z) (Category.id_comp _).symm y) :
    AbelianizedH1.mk W t p (schemeMap W z t r (𝟙 Z) h x) =
      AbelianizedH1.mk W t p (schemeMap W z t r (𝟙 Z) h y) := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  obtain ⟨c, hc, hcf⟩ := project (r := f) (t := z ≫ f) (Category.id_comp _).symm b
  obtain ⟨a, ha, haf⟩ := align hP hz hf (Category.id_comp _).symm x c (he.trans hc.symm)
  obtain ⟨u, hu, hur⟩ := project h a
  obtain ⟨v, hv, hvr⟩ := project h b
  obtain ⟨l, hlc, hl⟩ := H.difference hW hz a b fun w => (haf w).trans (hcf w)
  rw [← ha]
  apply Quot.sound
  refine ⟨u, v, hu, hv, l, hlc, fun w => ?_, fun w τ => ?_⟩
  · rw [hur, hvr, ← H.comm, hl, map_mul, map_inv]
  · rw [hur, H.conjugate_iff, map_mul, map_inv, hl, affinePointsTarget_smul]
    obtain ⟨w', rfl⟩ := W.surjective_proj τ
    rw [← map_mul, hl, hl, b.val.property, a.val.property]
    simp only [W.smul_def, smul_mul', smul_inv']
    group

include H in
/-- A witness of the abelianization relation downstairs modifies a rigid lift
without changing its cocenter class. -/
theorem lift_relation (hP : IsConnectedReductive P) (hz : IsCentral z)
    (hr : Function.Surjective pt(r)) (h : z ≫ r = 𝟙 Z ≫ t) (x : SchemeRigidH1 W z)
    (u v : RC(G,t)) (hu : schemeMap W z t r (𝟙 Z) h x = RigidH1.mk W u)
    (he : AbRelation W t p u v) :
    ∃ y : SchemeRigidH1 W z, schemeMap W z t r (𝟙 Z) h y = RigidH1.mk W v ∧
      schemeMap W z (z ≫ f) f (𝟙 Z) (Category.id_comp _).symm y =
      schemeMap W z (z ≫ f) f (𝟙 Z) (Category.id_comp _).symm x := by
  obtain ⟨a, ha, har⟩ := align hP hz hr h x u hu
  obtain ⟨l, hlc, hl, hconj⟩ := he
  let n (w : W.carrier) := pt(j) (l (W.proj w))
  have hn (w w' : W.carrier) : n (w * w') = n w * (a.val.val w * w • n w' * (a.val.val w)⁻¹) := by
    have e := hconj w (W.proj w')
    rw [← har, H.conjugate_iff, map_mul, map_inv, affinePointsTarget_smul] at e
    dsimp only [n]
    rw [map_mul, W.smul_def]
    exact inv_mul_eq_iff_eq_mul.mp e
  have h1 : n 1 = 1 := by
    have e := hn 1 1
    rw [cocycle_one, one_smul, inv_one, one_mul, one_mul, mul_one] at e
    exact (mul_eq_left.mp e.symm)
  let b : Cocycle W.carrier (Pts P) := ⟨fun w => n w * a.val.val w, by
    intro w w'
    simp only [hn, a.val.property, smul_mul']
    group⟩
  have hb : IsRigidCocycle W _ (pointSubgroup K z) b := by
    obtain ⟨hloc, φ, hφ, hm, hφa⟩ := a.property
    refine ⟨((hlc.comp pt(j)).comp_continuous W.continuous_proj).mul hloc, φ, hφ, hm, fun x => ?_⟩
    have e : n (W.incl x) = n 1 := by dsimp only [n]; rw [W.proj_incl, map_one]
    change n (W.incl x) * a.val.val (W.incl x) = _
    rw [e, h1, one_mul, hφa]
  refine ⟨RigidH1.mk W ⟨b, hb⟩, project_eq h _ v (fun w => ?_), ?_⟩
  · change pt(r) (pt(j) (l (W.proj w)) * a.val.val w) = _
    rw [map_mul, H.comm, har, ← hl, inv_mul_cancel_right]
  · rw [← ha]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Subtype.ext
    funext w
    change pt(f) (n w * a.val.val w) = pt(f) (a.val.val w)
    rw [map_mul, (H.ker (n w)).mpr ⟨_, rfl⟩, one_mul]

end IsCoverProjection

end Langlands.Endoscopy.Rigid.Reductive
