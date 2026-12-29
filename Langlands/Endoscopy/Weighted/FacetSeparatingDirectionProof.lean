import Langlands.Endoscopy.Weighted.FacetGradeKernelLieInputs
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.JointAction

/-! # Integral directions separating the root weights modulo the residue characteristic -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie
open Langlands.LinearAlgebra.RootDatumFaceHeight
  renaming faceHeight → rootFaceHeight
open Langlands.LinearAlgebra.RootDatumFaceHeight

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace SeparatingDirection

section Height

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {b : P.Base} {ν : Y}

/-- Deleting the simple roots on a wall can only decrease absolute height. -/
theorem face_bound [Finite I] (b : P.Base) (ν : Y) (j : I) :
    (rootFaceHeight b ν (P.rootSpanMem ℤ j)).natAbs ≤ Ngo.coxeterBound b - 1 := by
  have h := Ngo.natAbs_height_add_one_le_coxeterBound b j
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg j
  · have hz : P.root j = ∑ i ∈ b.support, (f i : ℤ) • P.root i := by simp [hf]
    rw [faceHeight_eq_sum b ν _ _ hz]
    rw [RootPairing.Base.height_eq_sum hz] at h
    have hlo : 0 ≤ ∑ i ∈ b.support, (f i : ℤ) * if P.root' i ν = 0 then 0 else 1 :=
      Finset.sum_nonneg fun i _ => by split <;> simp
    have hhi : (∑ i ∈ b.support, (f i : ℤ) * if P.root' i ν = 0 then 0 else 1) ≤
        ∑ i ∈ b.support, (f i : ℤ) := Finset.sum_le_sum fun i _ => by split <;> simp
    omega
  · have hz : P.root j = ∑ i ∈ b.support, (-(f i : ℤ)) • P.root i := by
      simp [hf, neg_smul, Finset.sum_neg_distrib]
    rw [faceHeight_eq_sum b ν _ _ hz]
    rw [RootPairing.Base.height_eq_sum hz] at h
    have hhi : (∑ i ∈ b.support, (-(f i : ℤ)) * if P.root' i ν = 0 then 0 else 1) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by split <;> simp
    have hlo : (∑ i ∈ b.support, -(f i : ℤ)) ≤
        ∑ i ∈ b.support, (-(f i : ℤ)) * if P.root' i ν = 0 then 0 else 1 :=
      Finset.sum_le_sum fun i _ => by split <;> simp
    omega

/-- Extend a form on the root span after multiplication by the Weyl group order. -/
theorem extend [Finite I] [Module.Free ℤ X] (P : RootDatum I X Y)
    (f : P.rootSpan ℤ →ₗ[ℤ] ℤ) : ∃ c : X →ₗ[ℤ] ℤ,
      ∀ i, c (P.root i) = (Nat.card P.weylGroup : ℤ) * f (P.rootSpanMem ℤ i) := by
  let := Ngo.finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  let T : X →ₗ[ℤ] X := Nat.card P.weylGroup • LinearMap.id - P.weylGroupRootRep.norm
  have hT : ∀ x, T x ∈ P.rootSpan ℤ := by
    intro x
    change Nat.card P.weylGroup • x - P.weylGroupRootRep.norm x ∈ P.rootSpan ℤ
    rw [Representation.norm, LinearMap.sum_apply, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun w _ => ?_
    change x - w • x ∈ P.rootSpan ℤ
    simpa only [neg_sub] using (P.rootSpan ℤ).neg_mem (DiagramCentersProof.weyl_sub_mem P w x)
  let S := T.codRestrict (P.rootSpan ℤ) hT
  have hS (i : I) : S (P.root i) = Nat.card P.weylGroup • P.rootSpanMem ℤ i := by
    apply Subtype.ext
    change Nat.card P.weylGroup • P.root i - P.weylGroupRootRep.norm (P.root i) =
      Nat.card P.weylGroup • P.root i
    rw [DiagramCentersProof.norm_kills_span P _ (P.rootSpanMem ℤ i).property, sub_zero]
  refine ⟨f ∘ₗ S, fun i => ?_⟩
  rw [LinearMap.comp_apply, hS, map_nsmul, nsmul_eq_mul]

variable {c : X →ₗ[ℤ] ℤ} {m : ℕ}

/-- On a positive root the scaled face height can only increase under a lattice
symmetry preserving root values. It suffices to check the simple roots. -/
theorem le_map (hdom : ∀ i ∈ b.support, 0 ≤ P.root' i ν)
    (hc : ∀ i, c (P.root i) = (m : ℤ) * rootFaceHeight b ν (P.rootSpanMem ℤ i))
    (g : X ≃ₗ[ℤ] X) (π : I ≃ I) (hg : ∀ i, g (P.root i) = P.root (π i))
    (hπ : ∀ i, P.root' (π i) ν = P.root' i ν) (j : I) (hj : 0 < P.root' j ν) :
    c (P.root j) ≤ c (g (P.root j)) := by
  have hs (i : I) (hi : i ∈ b.support) : c (P.root i) ≤ c (g (P.root i)) := by
    rw [hg, hc, hc, faceHeight_simple b ν i hi]
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    by_cases he : P.root' i ν = 0
    · rw [ite_eq_left he, faceHeight_root_of_eq_zero hdom _ ((hπ i).trans he)]
    · rw [ite_eq_right he]
      apply one_le_faceHeight_root_of_pos hdom
      rw [hπ]
      exact lt_of_le_of_ne (hdom i hi) (Ne.symm he)
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg j
  · rw [hf, map_sum, map_sum, map_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hs i hi) (Int.natCast_nonneg _)
  · exfalso
    have hz : P.root j = ∑ i ∈ b.support, (-(f i : ℤ)) • P.root i := by
      simp [hf, neg_smul, Finset.sum_neg_distrib]
    rw [root'_eq_sum b ν _ hz] at hj
    exact (not_le_of_gt hj) (Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (by simp) (hdom i hi))

/-- Invariance on all roots follows by inversion and passage to the opposite root. -/
theorem map_eq (hdom : ∀ i ∈ b.support, 0 ≤ P.root' i ν)
    (hc : ∀ i, c (P.root i) = (m : ℤ) * rootFaceHeight b ν (P.rootSpanMem ℤ i))
    (g : X ≃ₗ[ℤ] X) (π : I ≃ I) (hg : ∀ i, g (P.root i) = P.root (π i))
    (hπ : ∀ i, P.root' (π i) ν = P.root' i ν) (j : I) : c (g (P.root j)) = c (P.root j) := by
  have hinv (i : I) : g.symm (P.root i) = P.root (π.symm i) := by
    rw [LinearEquiv.symm_apply_eq, hg, Equiv.apply_symm_apply]
  have hπ' (i : I) : P.root' (π.symm i) ν = P.root' i ν := by
    simpa using (hπ (π.symm i)).symm
  have hpos (i : I) (hi : 0 < P.root' i ν) : c (g (P.root i)) = c (P.root i) := by
    refine le_antisymm ?_ (le_map hdom hc g π hg hπ i hi)
    have h := le_map hdom hc g.symm π.symm hinv hπ' (π i) (by rwa [hπ])
    rw [hinv, Equiv.symm_apply_apply] at h
    rwa [hg]
  rcases lt_trichotomy (P.root' j ν) 0 with h | h | h
  · have hj : P.root (P.reflectionPerm j j) = -P.root j := by
      rw [P.root_reflectionPerm, P.reflection_apply_self]
    have hh := hpos (P.reflectionPerm j j) (by
      change 0 < P.toLinearMap (P.root (P.reflectionPerm j j)) ν
      rw [hj, map_neg, LinearMap.neg_apply]
      exact neg_pos.mpr h)
    simpa only [hj, map_neg, neg_inj] using hh
  · rw [hg, hc, hc, faceHeight_root_of_eq_zero hdom _ h,
      faceHeight_root_of_eq_zero hdom _ ((hπ j).trans h)]
  · exact hpos j h

/-- Replace any integral form by one taking small values up to a common
factor prime to `p`, preserving its zero roots and its symmetries on roots. -/
theorem compress [Finite I] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : RootDatum I X Y) [P.IsReduced] {N p : ℕ} (hp : WaldspurgerGood N p)
    (hn : Module.finrank ℤ X ≤ N) (q : X →ₗ[ℤ] ℤ) :
    ∃ (c : X →ₗ[ℤ] ℤ) (M B : ℕ), ¬ p ∣ M ∧ 2 * B < p ∧
      (∀ i, ∃ a : ℤ, c (P.root i) = (M : ℤ) * a ∧ a.natAbs ≤ B) ∧
      (∀ i, c (P.root i) = 0 ↔ q (P.root i) = 0) ∧
      ∀ (g : X ≃ₗ[ℤ] X) (π : I ≃ I), (∀ i, g (P.root i) = P.root (π i)) →
        (∀ i, q (P.root (π i)) = q (P.root i)) → ∀ i, c (g (P.root i)) = c (P.root i) := by
  classical
  let := Fintype.ofFinite I
  let := Ngo.finite_weylGroup P
  let ν := P.flip.toPerfPair.symm q
  have he : P.flip.toLinearMap ν = q := P.flip.toPerfPair.apply_symm_apply q
  have hν (i : I) : P.root' i ν = q (P.root i) := LinearMap.congr_fun he _
  let F := Langlands.LinearAlgebra.RootDatumCoweightFace.coweightFace P ν
  let b := F.base
  have hd : ∀ i ∈ b.support, 0 ≤ P.root' i ν := face_dominant F
  obtain ⟨c, hc⟩ := extend P (rootFaceHeight b ν)
  have hu : ¬ p ∣ Nat.card P.weylGroup :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hn 2).trans hp.2.1)
      ((RootPairing.Equiv.weightHom P).comp P.weylGroup.subtype)
      ((RootPairing.Equiv.weightHom_injective P).comp Subtype.val_injective)
  have hcard : (Nat.card P.weylGroup : ℤ) ≠ 0 := by
    exact_mod_cast (show Nat.card P.weylGroup ≠ 0 from Nat.card_pos.ne')
  refine ⟨c, Nat.card P.weylGroup, Ngo.coxeterBound b - 1, hu, ?_,
    fun i => ⟨_, hc i, face_bound b ν i⟩, ?_, ?_⟩
  · have hb := ContractedAdNilpotence.three_mul_coxeterBound_lt hp P b hn
      (Module.finBasis ℤ X).equivFun
    omega
  · have hpos (i : I) (hi : 0 < q (P.root i)) : c (P.root i) ≠ 0 := by
      rw [hc]
      have h := one_le_faceHeight_root_of_pos hd i (by rwa [hν])
      exact mul_ne_zero hcard (by omega)
    intro i
    constructor
    · intro hz
      rcases lt_trichotomy (q (P.root i)) 0 with h | h | h
      · have hi : P.root (P.reflectionPerm i i) = -P.root i := by
          rw [P.root_reflectionPerm, P.reflection_apply_self]
        exfalso
        apply hpos (P.reflectionPerm i i) (by rwa [hi, map_neg, neg_pos])
        rw [hi, map_neg, hz, neg_zero]
      · exact h
      · exact (hpos i h hz).elim
    · intro h
      rw [hc, faceHeight_root_of_eq_zero hd i ((hν i).trans h), mul_zero]
  · intro g π hg hπ
    exact map_eq hd hc g π hg (fun i => by rw [hν, hν, hπ])

end Height

section Transport

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] {t : Transport R k}

/-- The affine shifts drop out of the displacement of two positions. -/
theorem displacement {z z' : ToralPoint D ℚ} (hz : t.Position z) (hz' : t.Position z') :
    ∃ q : D.X →ₗ[ℤ] ℤ, (∀ τ a, q (D.datum.root (t.index τ a)) = q (D.datum.root a)) ∧
      ∀ a : R, q (D.datum.root a) = 0 ↔ z (D.datum.root a) = z' (D.datum.root a) := by
  obtain ⟨M, hM, q, hq⟩ := SpecialTame.exists_int_multiple (z - z')
  have hm : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨q, ?_, ?_⟩
  · intro τ a
    apply Int.cast_injective (α := ℚ)
    rw [hq, hq, LinearMap.sub_apply, LinearMap.sub_apply]
    congr 1
    linarith [hz τ a, hz' τ a]
  · intro a
    rw [← Int.cast_eq_zero (α := ℚ), hq, LinearMap.sub_apply, mul_eq_zero,
      or_iff_right hm, sub_eq_zero]

/-- Average a form invariant on roots to obtain an invariant form on the
whole character lattice. The root values acquire the common factor `|H|`. -/
theorem average (d : D.X →ₗ[ℤ] ℤ)
    (hd : ∀ τ (a : R), d (t.weight τ (D.datum.root a)) = d (D.datum.root a))
    (H : Subgroup (D.X ≃ₗ[ℤ] D.X)) (hH : (H : Set _) = Set.range t.weight) [Finite H] :
    ∃ c : D.X →ₗ[ℤ] ℤ, (∀ τ χ, c (t.weight τ χ) = c χ) ∧
      ∀ a : R, c (D.datum.root a) = (Nat.card H : ℤ) * d (D.datum.root a) := by
  classical
  let := Fintype.ofFinite H
  have hmem : ∀ τ, t.weight τ ∈ H := fun τ => by
    have : t.weight τ ∈ (H : Set _) := hH ▸ Set.mem_range_self τ
    exact this
  have hpre : ∀ h : H, ∃ τ, t.weight τ = h := fun h => by
    have : (h : D.X ≃ₗ[ℤ] D.X) ∈ Set.range t.weight := hH ▸ h.2
    exact this
  refine ⟨∑ h : H, d ∘ₗ (h : D.X ≃ₗ[ℤ] D.X).toLinearMap, fun σ χ => ?_, fun a => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine Fintype.sum_equiv (Equiv.mulRight ⟨t.weight σ, hmem σ⟩) _ _ fun h => ?_
    rfl
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hterm (h : H) : d ((h : D.X ≃ₗ[ℤ] D.X) (D.datum.root a)) = d (D.datum.root a) := by
      obtain ⟨τ, hτ⟩ := hpre h
      rw [← hτ, hd]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The bound on absolute heights controls all differences, including differences
from the toral weight zero. -/
theorem separates {p M B : ℕ} (hp : p.Prime) (hu : ¬ p ∣ M) (hb : 2 * B < p)
    (c : D.X →ₗ[ℤ] ℤ) (hc : ∀ a : R, ∃ m : ℤ, c (D.datum.root a) = (M : ℤ) * m ∧
      m.natAbs ≤ B) : SeparatesWeights R p c := by
  have hw (v : ℤ) (hv : v ∈ insert 0 (Set.range fun a : R => c (D.datum.root a))) :
      ∃ m : ℤ, v = (M : ℤ) * m ∧ m.natAbs ≤ B := by
    rcases hv with rfl | ⟨a, rfl⟩
    · exact ⟨0, by simp, by simp⟩
    · exact hc a
  intro v hv w hw' hne
  obtain ⟨m, rfl, hm⟩ := hw v hv
  obtain ⟨n, rfl, hn⟩ := hw w hw'
  have hmn : m ≠ n := fun he => hne (by rw [he])
  rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]
  intro hd
  exact Nat.not_dvd_of_pos_of_lt (show 0 < (m - n).natAbs by omega)
    (show (m - n).natAbs < p by omega)
    ((hp.dvd_mul.mp hd).resolve_left hu)

/-- Apply face heights to the root datum of the chart, transferred through
its identifications of character lattices and root labels. -/
theorem of_datum {I X Y : Type*} [Finite I] [AddCommGroup X] [AddCommGroup Y]
    (Q : RootDatum I X Y) [Q.IsReduced] (e : D.X ≃ₗ[ℤ] X) (j : I ≃ R)
    (he : ∀ i, e (D.datum.root (j i)) = Q.root i)
    {N p : ℕ} (hp : WaldspurgerGood N p) (hn : Module.finrank ℤ D.X ≤ N)
    (H : Subgroup (D.X ≃ₗ[ℤ] D.X)) (hH : (H : Set _) = Set.range t.weight) [Finite H]
    (q : D.X →ₗ[ℤ] ℤ) (hq : ∀ τ a, q (D.datum.root (t.index τ a)) = q (D.datum.root a)) :
    ∃ c : D.X →ₗ[ℤ] ℤ, (∀ τ χ, c (t.weight τ χ) = c χ) ∧ SeparatesWeights R p c ∧
      ∀ a : R, c (D.datum.root a) = 0 ↔ q (D.datum.root a) = 0 := by
  let : Module.Free ℤ X := Module.Free.of_equiv e
  let : Module.Finite ℤ X := Module.Finite.equiv e
  have hr : Module.finrank ℤ X ≤ N := e.finrank_eq ▸ hn
  let q' := q ∘ₗ e.symm.toLinearMap
  have he' (i : I) : q' (Q.root i) = q (D.datum.root (j i)) := by
    change q (e.symm (Q.root i)) = _
    rw [← he, LinearEquiv.symm_apply_apply]
  obtain ⟨d, M, B, hu, hb, hsmall, hz, hsymm⟩ := compress Q hp hr q'
  let d' := d ∘ₗ e.toLinearMap
  have hd' (τ : TameOperator k) (a : R) : d' (t.weight τ (D.datum.root a)) =
      d' (D.datum.root a) := by
    let g := (e.symm.trans (t.weight τ)).trans e
    let π := j.trans ((t.index τ).trans j.symm)
    have hπ (i : I) : j (π i) = t.index τ (j i) := j.apply_symm_apply _
    have hg (i : I) : g (Q.root i) = Q.root (π i) := by
      change e (t.weight τ (e.symm (Q.root i))) = _
      rw [← he, LinearEquiv.symm_apply_apply, t.root, ← he, hπ]
    have hq' (i : I) : q' (Q.root (π i)) = q' (Q.root i) := by rw [he', he', hπ, hq]
    obtain ⟨i, rfl⟩ := j.surjective a
    have h := hsymm g π hg hq' i
    rw [← he] at h
    change d (e (t.weight τ (e.symm (e (D.datum.root (j i)))))) = _ at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨c, hc, hc'⟩ := average d' hd' H hH
  have hunit : ¬ p ∣ Nat.card H :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hn 2).trans hp.2.1) H.subtype
      Subtype.val_injective
  have hprod : ¬ p ∣ Nat.card H * M := fun h => hu ((hp.1.dvd_mul.mp h).resolve_left hunit)
  have hroot (i : I) : c (D.datum.root (j i)) = (Nat.card H : ℤ) * d (Q.root i) := by
    rw [← he]
    exact hc' _
  refine ⟨c, hc, separates hp.1 hprod hb c ?_, ?_⟩
  · intro a
    obtain ⟨i, rfl⟩ := j.surjective a
    obtain ⟨v, hv, hv'⟩ := hsmall i
    exact ⟨v, by rw [hroot, hv, Nat.cast_mul, mul_assoc], hv'⟩
  · intro a
    obtain ⟨i, rfl⟩ := j.surjective a
    have hpos : (Nat.card H : ℤ) ≠ 0 := by exact_mod_cast (show Nat.card H ≠ 0 from Nat.card_pos.ne')
    rw [hroot, mul_eq_zero, or_iff_right hpos, hz, he']

end Transport

end SeparatingDirection

/-- Every noncentral displacement of two positions admits an invariant integral
direction with the same vanishing roots and separated weights. -/
theorem separatingDirection : SeparatingDirectionStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t z z' N hp hn _ ht hz hz' hdiff
  obtain ⟨q, hq, hzero⟩ := SeparatingDirection.displacement hz hz'
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let p := C.p.toSplitPinning
  let : p.rootDatum.IsReduced := p.isReduced
  obtain ⟨c, hc, hsep, he⟩ := SeparatingDirection.of_datum p.rootDatum C.L.weight C.L.index
    C.L.root hp hn H hH q hq
  refine ⟨c, hc, hsep, fun a h => (he a).mpr ((hzero a).mpr h), ?_⟩
  obtain ⟨a, ha⟩ := hdiff
  exact ⟨a, fun h => ha ((hzero a).mp ((he a).mp h))⟩

end Langlands.Endoscopy.Weighted.Facet
