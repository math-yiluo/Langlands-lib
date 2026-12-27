import Langlands.Endoscopy.Rigid.AbelianizedBijectiveProof
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.SimplyConnected.UniversalPropertyProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Realizing a simply connected cover inside a central extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.Reductive

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {P G A S D E : GroupScheme (Spec (CommRingCat.of F))}

local notation "𝔸" => CommAlgCat.of F K
local notation "Pts" G:max => affinePoints G 𝔸
local notation "pt(" f ")" => affinePointsTarget _ f 𝔸

variable (K) in
/-- Point conditions for comparing a cocenter `f` of `P` with the derived cover
`p` of `G` through `r`. The inclusion `j` identifies that cover with the kernel of `f`. -/
structure IsCoverProjection
    (r : P ⟶ G) (f : P ⟶ S) (p : A ⟶ G) (j : A ⟶ P) : Prop where
  comm : ∀ a : Pts A, pt(r) (pt(j) a) = pt(p) a
  inj : Function.Injective pt(j)
  ker : ∀ x : Pts P, pt(f) x = 1 ↔ ∃ a, pt(j) a = x
  central : ∀ x : Pts P, pt(r) x ∈ Subgroup.center (Pts G) → x ∈ Subgroup.center (Pts P)
  decomp : ∀ x : Pts P, ∃ (c : Pts P) (a : Pts A), c ∈ Subgroup.center (Pts P) ∧
    pt(r) c ∈ Subgroup.center (Pts G) ∧ x = c * pt(j) a

private theorem point_center [IsAlgClosed K] (hG : IsConnectedReductive G) (x : Pts G)
    (hx : x ∈ Subgroup.center (Pts G)) : x ∈ (center G).carrier (pointTest F K) := by
  have := hG.smooth
  have := hG.isAffineHom
  let e : LocalGroupIso G G (pointTest F K) := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  have he : localConjComposite e e x = e := by
    apply localGroupIso_eq_of_isoPoints
    intro a
    change (𝟙 _ ≫ x) * a * (𝟙 _ ≫ x)⁻¹ = a
    rw [Category.id_comp, ← Subgroup.mem_center_iff.mp hx a, mul_inv_cancel_right]
  intro T b g
  have h := congrArg (fun f : LocalGroupIso G G (pointTest F K) => f.toFun b g) he
  change (b ≫ x) * g * (b ≫ x)⁻¹ = g at h
  exact mul_inv_eq_iff_eq_mul.mp h

private theorem central_preimage [IsAlgClosed K] (hP : IsConnectedReductive P)
    (hG : IsConnectedReductive G) (r : P ⟶ G) (hr : IsCentral (kernelι r)) (x : Pts P)
    (hx : pt(r) x ∈ Subgroup.center (Pts G)) : x ∈ Subgroup.center (Pts P) := by
  have hc := point_center hG _ hx
  have hz : x ∈ (center P).carrier (pointTest F K) := by
    apply SecondCenter.secondCenterTrivial_of_centralDerivedProduct
      reductiveCentralDerivedProduct F P hP
    intro T b g
    apply (isCentral_kernelι_iff r).mp hr
    have e : Commute (b ≫ x ≫ r.hom.hom) (g ≫ r.hom.hom) := hc T b (g ≫ r.hom.hom)
    simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
    rw [e.eq, mul_inv_cancel_right, mul_inv_cancel]
  exact Subgroup.mem_center_iff.mpr fun a => (commute_of_mem_center hz a).eq.symm

/-- A central surjection with simply connected derived group upstairs identifies
that derived group with the specified simply connected cover downstairs. -/
theorem exists_coverProjection [IsAlgClosed K] (hP : IsConnectedReductive P)
    {d : D ⟶ P} (hd : IsDerivedSubgroup d) (hD : IsSimplyConnected D)
    {e : E ⟶ G} {π : A ⟶ E} (hG : IsSimplyConnectedDerivedCover e π)
    {r : P ⟶ G} [Surjective r.hom.hom.left] (hr : IsCentral (kernelι r))
    (hs : Function.Surjective pt(r)) {f : P ⟶ S}
    (hf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) f) :
    ∃ j : A ⟶ P, IsCoverProjection K r f (π ≫ e) j := by
  have hπ := hG.isSimplyConnectedCover
  let l := hd.map hG.isDerivedSubgroup r
  have hl : IsCentralIsogeny l := hd.isCentralIsogeny_map hG.isDerivedSubgroup r
    hP hG.isConnectedReductive hr
  have hL : IsSimplyConnectedCover l := ⟨hπ.isSemisimple, hD, hl,
    simplyConnectedCentralCoverUniversalProperty F D E l hD hπ.isSemisimple hl⟩
  let i := hπ.iso hL
  let j := i.hom ≫ d
  have hj : j ≫ r = π ≫ e := by
    change (i.hom ≫ d) ≫ r = _
    rw [Category.assoc, ← hd.map_comp hG.isDerivedSubgroup r, ← Category.assoc,
      hπ.iso_hom_comp hL]
  have hm := hd.1.mono_overHom
  have hji : Mono j.hom.hom := by unfold j; rw [Grp.comp_hom_hom]; infer_instance
  have hpre (x : Pts D) : ∃ a : Pts A, pt(j) a = pt(d) x := by
    refine ⟨x ≫ i.inv.hom.hom, ?_⟩
    change (x ≫ i.inv.hom.hom) ≫ (i.hom ≫ d).hom.hom = x ≫ d.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, i.inv_hom_id_assoc]
  refine ⟨j, fun a => ?_, fun _ _ h => (cancel_mono j.hom.hom).mp h, fun x => ?_,
    central_preimage hP hG.isConnectedReductive r hr, fun x => ?_⟩
  · change (a ≫ j.hom.hom) ≫ r.hom.hom = _
    rw [Category.assoc, ← Grp.comp_hom_hom, hj]
    rfl
  · change x ≫ f.hom.hom = 1 ↔ _
    rw [← mem_range_kernelι_iff, hf.2.2.2, SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact hpre y
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ i.hom.hom.hom, ?_⟩
      rw [Category.assoc, ← Grp.comp_hom_hom]
      rfl
  · obtain ⟨c, y, hc, hy⟩ := hP.exists_central_mul_derived hd K x
    obtain ⟨a, ha⟩ := hpre y
    refine ⟨c, a, Subgroup.mem_center_iff.mpr fun g => (commute_of_mem_center hc g).eq.symm,
      Subgroup.mem_center_iff.mpr ?_, by rw [ha, hy]⟩
    intro g
    obtain ⟨z, rfl⟩ := hs g
    rw [← map_mul, ← map_mul, (commute_of_mem_center hc z).eq]

/-- Conjugation in the larger group realizes the lifted conjugation used in
Kaletha's relation. This also proves independence of the central decomposition. -/
theorem IsCoverProjection.conjugate_iff {r : P ⟶ G} {f : P ⟶ S} {p : A ⟶ G} {j : A ⟶ P}
    (H : IsCoverProjection K r f p j) (x : Pts P) (a b : Pts A) :
    IsLiftedConjugate p (pt(r) x) a b ↔ pt(j) b = x * pt(j) a * x⁻¹ := by
  constructor
  · rintro ⟨c, t, hc, he, rfl⟩
    have hz : x * (pt(j) t)⁻¹ ∈ Subgroup.center (Pts P) := by
      apply H.central
      rw [map_mul, map_inv, H.comm, he, mul_inv_cancel_right]
      exact hc
    have heq := Subgroup.mem_center_iff.mp hz (pt(j) t * pt(j) a * (pt(j) t)⁻¹)
    rw [map_mul, map_mul, map_inv]
    calc
      _ = (pt(j) t * pt(j) a * (pt(j) t)⁻¹) * (x * (pt(j) t)⁻¹) *
          (x * (pt(j) t)⁻¹)⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = _ := by rw [heq]; group
  · intro he
    obtain ⟨c, t, hc, hr, hx⟩ := H.decomp x
    refine ⟨pt(r) c, t, hr, by rw [hx, map_mul, H.comm], H.inj ?_⟩
    rw [he, hx, map_mul, map_mul, map_inv]
    calc
      _ = c * (pt(j) t * pt(j) a * (pt(j) t)⁻¹) * c⁻¹ := by group
      _ = _ := by rw [← Subgroup.mem_center_iff.mp hc, mul_inv_cancel_right]

end Langlands.Endoscopy.Rigid.Reductive
