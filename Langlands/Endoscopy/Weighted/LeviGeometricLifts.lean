import Langlands.Endoscopy.Weighted.DiagramLeviCoverProof
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof
import Langlands.Endoscopy.Weighted.OrbitComparison
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage

/-! # Geometric lifts of the rational Levi action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite
open GaloisPointComparison Nonstandard CentralProjection GeometricLie LieOrbitFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

namespace RationalLifts

section Group
variable {Γ S R G : Type*} [Group Γ] [Group S] [Group R] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G]
  (φ : S →* G) (ρ : R →* G) (H : Subgroup G) (s : R → S) (z : R → G)
  (hz : ∀ a, z a ∈ H) (eqn : ∀ a, ρ a = z a * φ (s a))
  (hc : H ≤ Subgroup.center G) (hp : H.comap φ ≤ Subgroup.center S)

include hc hp in
private theorem difference {x y : S} {v w : G} (hv : v ∈ H) (hw : w ∈ H)
    (h : v * φ x = w * φ y) : x⁻¹ * y ∈ Subgroup.center S := by
  apply hp
  rw [Subgroup.mem_comap, map_mul, map_inv]
  have he : φ y = (w⁻¹ * v) * φ x := by rw [mul_assoc, h, inv_mul_cancel_left]
  have hm := H.mul_mem (H.inv_mem hw) hv
  rw [he, (Subgroup.mem_center_iff.mp (hc hm) (φ x)).symm, inv_mul_cancel_left]
  exact hm

include hz eqn hc hp in
private theorem defects (hφ : ∀ (σ : Γ) x, φ (σ • x) = σ • φ x)
    (hρ : ∀ (σ : Γ) x, σ • ρ x = ρ x) (hH : ∀ (σ : Γ) x, x ∈ H → σ • x ∈ H) :
    (∀ a, s a ∈ adjointLifts Γ S) ∧
    (∀ a b, (s a * s b)⁻¹ * s (a * b) ∈ Subgroup.center S) := by
  constructor
  · intro a σ
    apply difference φ H hc hp (hz a) (hH σ _ (hz a))
    rw [hφ, ← smul_mul', ← eqn, hρ]
  · intro a b
    apply difference φ H hc hp (H.mul_mem (hz a) (hz b)) (hz _)
    rw [← eqn, map_mul ρ, eqn, eqn, map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (z b), ← mul_assoc (φ (s a)), Subgroup.mem_center_iff.mp (hc (hz b))]

end Group

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G L C : GroupScheme (Spec (CommRingCat.of F))} {d : L ⟶ G} {π : C ⟶ L}

private theorem central_preimage (h : IsSimplyConnectedDerivedCover d π)
    {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ C.X)
    (hx : x ≫ (π ≫ d).hom.hom ∈ (center G).carrier T) :
    x ∈ (center C).carrier T := by
  apply SecondCenter.secondCenterTrivial_of_centralDerivedProduct reductiveCentralDerivedProduct F C
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  intro T' b y
  apply h.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
  rw [← h.comp_eq_one_iff]
  have hc := hx T' b (y ≫ (π ≫ d).hom.hom)
  rw [← Category.assoc] at hc
  simp only [MonObj.mul_comp, GrpObj.inv_comp]
  rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel]

private theorem restrict_center {M : GroupScheme (Spec (CommRingCat.of F))} (i : M ⟶ G)
    [Mono i.hom.hom] {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ M.X)
    (hx : x ≫ i.hom.hom ∈ (center G).carrier T) : x ∈ (center M).carrier T := by
  intro V a y
  apply (cancel_mono i.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc]
  exact (hx V a (y ≫ i.hom.hom)).eq

open LeviCoverIndexProof
variable {p n : DiagramPinned F K} (f : p.group ⟶ n.group)

/-- A lift to the geometric points of the covering Levi and the central
    factor needed to recover each original rational element. -/
structure Decomposition where
  lifts : RationalLifts (K ≃ₐ[F] K) (Points K p.group) (rationalPoints n.group)
  z : rationalPoints n.group → Points K n.group
  central : ∀ a, z a ∈ (center n.group).carrier _
  split : ∀ a, pointExtend F K n.group a = z a * ((lifts.lift a).val ≫ f.hom.hom)

/-- Every ambient Levi preimage supplies the lifts, including the
    Galois and multiplicative defects in the geometric centre. -/
theorem exists_decomposition [IsAlgClosed K] (hf : IsAmbientLeviCover (p := p) (n := n) f) :
    Nonempty (Decomposition (p := p) (n := n) f) := by
  obtain ⟨G, D, C, d, π, A, a, i, j, h, -, hi, hj, hsq, hr⟩ := hf
  have : Mono i.hom.hom := hi.1
  have : Mono j.hom.hom := hj.mono_overHom
  have : IsAffineHom G.X.hom := h.isConnectedReductive.isAffineHom
  choose s z hz he using fun r : rationalPoints n.group =>
    DiagramLeviCoverProof.exists_lift h hi hsq hr (pointExtend F K n.group r)
  let φ : Points K p.group →* Points K G :=
    p.group.affinePointsTarget (f ≫ i) (CommAlgCat.of F K)
  let ρ : rationalPoints n.group →* Points K G := (pointExtend F K G).comp (rationalPoints.map i)
  let H : Subgroup (Points K G) := (center G).carrier _
  have hρ (r : rationalPoints n.group) : ρ r = (z r ≫ i.hom.hom) * φ (s r) := by
    rw [show ρ r = pointExtend F K n.group r ≫ i.hom.hom from pointExtend_map i r, he,
      MonObj.mul_comp, Category.assoc]
    rfl
  have hH : H ≤ Subgroup.center (Points K G) := by
    intro x hx
    exact Subgroup.mem_center_iff.mpr fun y => (commute_of_mem_center hx y).symm.eq
  have hp : H.comap φ ≤ Subgroup.center (Points K p.group) := by
    intro x hx
    have ht : (x ≫ j.hom.hom) ≫ (π ≫ d).hom.hom ∈ (center G).carrier _ := by
      rw [Category.assoc, ← Grp.comp_hom_hom, hsq]
      exact hx
    have hm := restrict_center j x (central_preimage h _ ht)
    exact Subgroup.mem_center_iff.mpr fun y => (commute_of_mem_center hm y).symm.eq
  obtain ⟨hg, hm⟩ := defects φ ρ H s (fun r => z r ≫ i.hom.hom) hz hρ hH hp
    (fun σ x => conjugate_comp (f ≫ i) σ x) (fun σ r => conjugate_pointExtend G σ _)
    (fun σ x hx => (center G).comp_mem _ hx)
  exact ⟨⟨⟨fun r => ⟨s r, hg r⟩, hm⟩, z, fun r => restrict_center i _ (hz r), he⟩⟩

end RationalLifts
end Langlands.Endoscopy.Weighted
