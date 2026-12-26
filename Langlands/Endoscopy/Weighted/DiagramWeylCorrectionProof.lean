import Langlands.Endoscopy.Weighted.DiagramWeylCorrection
import Langlands.Endoscopy.Weighted.DiagramWeylLangProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Matching the two Frobenius corrections on reference tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

namespace DiagramWeylCorrectionProof

section Algebra

variable {C G T : Type*} [Group C] [Group G] [CommGroup T]

/-- Subgroups normalized by `a` and by `b` are normalized by `a * b`. -/
theorem map_conj_mul_eq (K : Subgroup C) {a b : C}
    (ha : K.map (MulAut.conj a).toMonoidHom = K) (hb : K.map (MulAut.conj b).toMonoidHom = K) :
    K.map (MulAut.conj (a * b)).toMonoidHom = K := by
  have e : (MulAut.conj (a * b)).toMonoidHom =
      (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom := by
    ext x
    simp [mul_assoc]
  rw [e, ← Subgroup.map_map, hb, ha]

/-- A subgroup normalized by `a` is normalized by `a⁻¹`. -/
theorem map_conj_inv_eq (K : Subgroup C) {a : C}
    (ha : K.map (MulAut.conj a).toMonoidHom = K) :
    K.map (MulAut.conj a⁻¹).toMonoidHom = K := by
  conv_lhs => rw [← ha]
  rw [Subgroup.map_map]
  have e : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom = MonoidHom.id C := by
    ext x
    simp [mul_assoc]
  rw [e, Subgroup.map_id]

/-- If `p` and `m` act in the same way on `b` by conjugation, then `p⁻¹ * m` commutes
with `b`. -/
theorem commute_inv_mul_of_conj_eq {p m b : C} (h : MulAut.conj p b = MulAut.conj m b) :
    Commute (p⁻¹ * m) b := by
  rw [MulAut.conj_apply, MulAut.conj_apply] at h
  show p⁻¹ * m * b = b * (p⁻¹ * m)
  calc p⁻¹ * m * b = p⁻¹ * (m * b * m⁻¹) * m := by group
    _ = p⁻¹ * (p * b * p⁻¹) * m := by rw [h]
    _ = b * (p⁻¹ * m) := by group

/-- Let `N₁` and `N₂` act on the image of the commutative group `T` through `w₁` and `w₂`.
If `N₂⁻¹ * N₁ = n * i z`, then `n` acts on that image through `w₂⁻¹ ∘ w₁`. -/
theorem conj_apply_eq_symm (i : T →* G) (w₁ w₂ : MulAut T) {N₁ N₂ n : G} {z : T}
    (h₁ : ∀ x, i (w₁ x) = MulAut.conj N₁ (i x)) (h₂ : ∀ x, i (w₂ x) = MulAut.conj N₂ (i x))
    (hn : N₂⁻¹ * N₁ = n * i z) (x : T) :
    MulAut.conj n (i x) = i (w₂.symm (w₁ x)) := by
  have hn' : n = N₂⁻¹ * N₁ * (i z)⁻¹ := by rw [hn, mul_inv_cancel_right]
  have hc : (i z)⁻¹ * i x * i z = i x := by
    rw [← map_inv, ← map_mul, ← map_mul, mul_comm z⁻¹ x, inv_mul_cancel_right]
  have h2 : N₂⁻¹ * i (w₁ x) * N₂ = i (w₂.symm (w₁ x)) := by
    have h3 := h₂ (w₂.symm (w₁ x))
    rw [MulEquiv.apply_symm_apply, MulAut.conj_apply] at h3
    rw [h3]
    group
  rw [← h2, h₁, MulAut.conj_apply, MulAut.conj_apply, hn']
  calc N₂⁻¹ * N₁ * (i z)⁻¹ * i x * (N₂⁻¹ * N₁ * (i z)⁻¹)⁻¹
      = N₂⁻¹ * N₁ * ((i z)⁻¹ * i x * i z) * N₁⁻¹ * N₂ := by group
    _ = N₂⁻¹ * (N₁ * i x * N₁⁻¹) * N₂ := by rw [hc]; group

/-- An element acting on the image of `i` through an automorphism of the source
normalizes that image. -/
theorem range_map_conj_eq (i : T →* G) (e : T ≃* T) {n : G}
    (h : ∀ x, MulAut.conj n (i x) = i (e x)) :
    i.range.map (MulAut.conj n).toMonoidHom = i.range := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨i (e.symm x), ⟨_, rfl⟩, ?_⟩
    change MulAut.conj n (i (e.symm x)) = i x
    rw [h, MulEquiv.apply_symm_apply]

end Algebra

section Points

/-- Homomorphisms of group schemes commute with the Galois action on points. -/
theorem affinePointsTarget_smul {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G H : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H) (σ : K ≃ₐ[k] K)
    (g : G.affinePoints (CommAlgCat.of k K)) :
    G.affinePointsTarget f (CommAlgCat.of k K) (σ • g) =
      σ • G.affinePointsTarget f (CommAlgCat.of k K) g := by
  change G.affinePointsTarget f _ (GaloisPoint.conjugate k K G σ g) =
    GaloisPoint.conjugate k K H σ _
  simp only [affinePointsTarget_apply, GaloisPoint.conjugate, affinePointMap_apply,
    Category.assoc]

/-- Over an algebraically closed field, a rational point of a connected reductive group
commuting with every rational point of a maximal torus is a point of that torus. -/
theorem mem_range_of_commute_rationalPoints {k : Type u} [Field k] [IsAlgClosed k]
    {C : GroupScheme (Spec (CommRingCat.of k))} (hC : IsConnectedReductive C)
    {R : CommGroupScheme (Spec (CommRingCat.of k))} (r : R.toGrp ⟶ C) (hr : IsMaximalTorus r)
    (c : rationalPoints C) (hc : ∀ s : rationalPoints R.toGrp, Commute c (rationalPoints.map r s)) :
    c ∈ (rationalPoints.map r).range := by
  have : IsAffineHom C.X.hom := hC.isAffineHom
  have : Smooth R.toGrp.X.hom := hr.1.smooth
  have : IsReduced R.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      k R.toGrp.X.left R.toGrp.X.hom
  have key : ∀ z : rationalPoints R.toGrp,
      z ≫ r.hom.hom ≫ (C.innerIso c).hom.hom.hom = z ≫ r.hom.hom := by
    intro z
    rw [← Category.assoc, comp_innerIso_hom, C.constantPoint_self]
    have h := (hc z).eq
    change c * (z ≫ r.hom.hom) = (z ≫ r.hom.hom) * c at h
    rw [h, mul_inv_cancel_right]
  have h' : (r ≫ (C.innerIso c).hom).hom.hom = r.hom.hom := by
    rw [Grp.comp_hom_hom]
    exact hom_ext_rationalPoints fun z => key z
  have hgrp : r ≫ (C.innerIso c).hom = r := hom_ext_points fun V x => by rw [h']
  have hz := (mem_torusCentralizer_base_iff r c).mpr hgrp
  rw [maximalTorusCentralizer k C hC R r hr] at hz
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hz
  exact ⟨s, hs⟩

open GaloisPointComparison in
/-- A point of a connected reductive group over an algebraically closed extension that
commutes with the points of a maximal torus is a point of that torus. -/
theorem mem_range_of_commute {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {C : GroupScheme (Spec (CommRingCat.of k))} (hC : IsConnectedReductive C)
    {R : CommGroupScheme (Spec (CommRingCat.of k))} (r : R.toGrp ⟶ C) (hr : IsMaximalTorus r)
    (c : C.affinePoints (CommAlgCat.of k K))
    (hc : ∀ s, Commute c (GroupScheme.affinePointsTarget R.toGrp r (CommAlgCat.of k K) s)) :
    c ∈ (GroupScheme.affinePointsTarget R.toGrp r (CommAlgCat.of k K)).range := by
  have : Smooth C.X.hom := hC.smooth
  have : IsAffineHom C.X.hom := hC.isAffineHom
  have hCK : IsConnectedReductive (baseChanged k K C) :=
    connectedReductiveFieldExtensionStatement k K C hC
  have hrK := (maximalTorusBaseChange k K C R r hr.1 hr.2.1).mp hr
  let eC := baseChangeCoeffEquiv k K C
  let eR := baseChangeCoeffEquiv k K R.toGrp
  obtain ⟨s, hs⟩ := mem_range_of_commute_rationalPoints hCK _ hrK (eC.symm c) (fun s => by
    have h2 := baseChangeCoeffEquiv_map k K r s
    have h3 := (hc (eR s)).map eC.symm
    rwa [← h2, MulEquiv.symm_apply_apply] at h3)
  refine ⟨eR s, ?_⟩
  have h2 := baseChangeCoeffEquiv_map k K r s
  exact h2.symm.trans ((congrArg eC hs).trans (eC.apply_symm_apply c))

end Points

end DiagramWeylCorrectionProof

open DiagramWeylCorrectionProof in
/-- `DiagramWeylLangStatement` implies `DiagramWeylCorrectionStatement`. -/
theorem diagramWeylCorrection_of_lang (hw : DiagramWeylLangStatement.{u}) :
    DiagramWeylCorrectionStatement.{u} := by
  intro F _ _ _ _ _ G H C hC L hL R T U r v t u hr ht P hP
  dsimp only
  intro q hcomp h hh
  have : IsAlgClosed (SeparableClosure F) := IsSepClosed.isAlgClosed_of_perfectField _
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  obtain ⟨w₁, ⟨n₁, hn₁J, hn₁⟩, hw₁⟩ := hcomp.frobenius
  obtain ⟨w₂, ⟨n₂, hn₂J, hn₂⟩, hw₂⟩ := hcomp.lift _ hh
  have hmJ := map_conj_mul_eq _ (map_conj_inv_eq _ hn₂J) hn₁J
  obtain ⟨a, ha, hconj⟩ := hw F C hC L hL R r hr P hP (n₂⁻¹ * n₁) hmJ
  obtain ⟨s, hs⟩ := mem_range_of_commute hC r hr _
    (fun s => commute_inv_mul_of_conj_eq (hconj _ ⟨s, rfl⟩))
  obtain ⟨z, hz⟩ := hcomp.torus (Subgroup.mem_map_of_mem _ ⟨s, rfl⟩)
  refine ⟨a, ha, ?_⟩
  have hn : (C.affinePointsTarget v _ n₂)⁻¹ * C.affinePointsTarget v _ n₁ =
      C.affinePointsTarget v _ a * (diagramFrobenius F • C.affinePointsTarget v _ a)⁻¹ *
        GroupScheme.affinePointsTarget T.toGrp t _ z := by
    rw [hz, hs, ← affinePointsTarget_smul]
    simp only [map_mul, map_inv]
    group
  have hkey := conj_apply_eq_symm _ w₁ w₂ hn₁ hn₂ hn
  refine ⟨range_map_conj_eq _ (w₁.trans w₂.symm) hkey, ?_⟩
  intro x y hxy
  have hy : y = w₂.symm (w₁ (diagramFrobenius F • x)) :=
    (cancel_mono t.hom.hom).mp (hxy.trans (hkey _))
  rw [hw₂ y, hy, MulEquiv.apply_symm_apply, ← hw₁, affinePointsTarget_smul]

/-- Match the two Frobenius corrections using Lang's equation modulo the reference torus. -/
theorem diagramWeylCorrection : DiagramWeylCorrectionStatement.{u} :=
  diagramWeylCorrection_of_lang diagramWeylLang

end Langlands.Endoscopy.Weighted
