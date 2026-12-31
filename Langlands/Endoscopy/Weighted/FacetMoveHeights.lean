import Langlands.Endoscopy.Weighted.FacetMoveSection
import Langlands.Endoscopy.Weighted.FacetRestrictedHeightProof
import Langlands.Endoscopy.Weighted.FacetTameRepresentativeProof
import Langlands.Endoscopy.Weighted.FacetShiftProof

/-! # Preserving the rational character heights of an apartment move -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Move

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable PositionDescent
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t s : Transport R k} {v w v' w' : ToralPoint D ℚ} {N e : ℕ}

local notation "K" => SeparableClosure F

/-- Equality of height displacements on rational characters. -/
def SameHeight (C : Chart R P) (v w v' w' : ToralPoint D ℚ) : Prop :=
  ∀ χ, (w' - v') (LeviHeight.restrict C.p C.L χ) = (w - v) (LeviHeight.restrict C.p C.L χ)

/-- Summing a functional over the split Weyl group kills roots and scales
all weights annihilating the coroots by the same nonzero integer. -/
private theorem centralize (C : Chart R P) (z : ToralPoint D ℚ) :
    ∃ (z' : ToralPoint D ℚ) (m : ℚ), m ≠ 0 ∧ (∀ a : R, z' (D.datum.root a) = 0) ∧
      ∀ χ, (∀ a : R, D.datum.toLinearMap χ (D.datum.coroot a) = 0) → z' χ = m * z χ := by
  classical
  let p := C.p.toSplitPinning
  let := Ngo.finite_weylGroup p.rootDatum
  let := Fintype.ofFinite p.rootDatum.weylGroup
  let u (a : D.X) := ∑ g : p.rootDatum.weylGroup, z (C.L.weight.symm (g • C.L.weight a))
  let z' : ToralPoint D ℚ := (AddMonoidHom.mk' u (by
    intro x y
    simp only [u, map_add, smul_add, Finset.sum_add_distrib])).toIntLinearMap
  refine ⟨z', Fintype.card p.rootDatum.weylGroup, by positivity, ?_, ?_⟩
  · intro a
    obtain ⟨j, rfl⟩ := C.L.index.surjective a
    let h := RootPairing.weylGroup.ofIdx p.rootDatum j
    have he : h • p.rootDatum.root j = -p.rootDatum.root j := p.rootDatum.reflection_apply_self j
    have hn : z' (-(D.datum.root (C.L.index j))) = z' (D.datum.root (C.L.index j)) := by
      change u _ = u _
      unfold u
      rw [map_neg, C.L.root, ← he]
      exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => by rw [← mul_smul]; rfl)
    rw [map_neg] at hn
    exact neg_eq_self.mp hn
  · intro χ hχ
    have hf (g : p.rootDatum.weylGroup) : g • C.L.weight χ = C.L.weight χ := by
      obtain ⟨g, hg⟩ := g
      change g • C.L.weight χ = _
      induction hg using RootPairing.weylGroup.induction with
      | one => rw [one_smul]
      | mul g h _ _ hg hh => rw [mul_smul, hh, hg]
      | mem j =>
        change p.rootDatum.reflection j _ = _
        rw [RootPairing.reflection_apply]
        have hz : p.rootDatum.coroot' j (C.L.weight χ) = 0 :=
          (C.L.pairing j χ).trans (hχ _)
        rw [hz, zero_smul, sub_zero]
    change u χ = _
    simp [u, hf, nsmul_eq_mul]

/-- Paired charts impose the same height condition even when the root
values have changed. -/
theorem SameHeight.transfer {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
    {Q : TameGrading B'} {E : Chart R Q} (h : SameHeight C v w v' w')
    (ht : C.Realizes t) (ht' : E.Realizes t) : SameHeight E v w v' w' := by
  obtain ⟨z, m, hm, hz, he⟩ := centralize C ((w' - v') - (w - v))
  have hc (χ) : z (LeviHeight.restrict C.p C.L χ) = 0 := by
    rw [he _ (fun a => LeviHeight.restrict_coroot C.p C.L χ a.2), LinearMap.sub_apply, h χ,
      sub_self, mul_zero]
  intro χ
  have hχ := OriginMove.central_apply_fixed ht z hz hc _
    (Chart.Restricts.weight_restrict ht' (Chart.Restricts.refl E) χ)
  rw [he _ (fun a => LeviHeight.restrict_coroot E.p E.L χ a.2), LinearMap.sub_apply] at hχ
  exact sub_eq_zero.mp ((mul_eq_zero.mp hχ).resolve_left hm)

theorem height_tame {g : GeometricLie.Points K C.G} {n : rationalPoints C.G}
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) (hn : C.CarriesTo g v w n)
    (χ : rationalCharacters C.G) : ¬ ringChar k ∣ ((w - v) (LeviHeight.restrict C.p C.L χ)).den := by
  have h := hn.height χ
  have hmem : ((Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K)
      (g ≫ χ.toMul.hom.hom)).val : K) ∈ B.tameField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ =>
      character_fixed C.G g χ σ (hg σ hσ)
  obtain ⟨q, hq, hqe⟩ := val_tame hmem (Units.ne_zero _)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, valuationHeight C.G n χ = (j : ℝ) :=
    ⟨_, by simp [valuationHeight]; exact (Int.cast_neg _).symm⟩
  rw [hqe, hj, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
  have h' : q + j = (w - v) (LeviHeight.restrict C.p C.L χ) := by exact_mod_cast h
  have hp := CharP.char_is_prime k (ringChar k)
  rw [← h']
  exact primeDen_add hp hq (by simpa using hp.not_dvd_one)

/-- Replace points with tame root values by tame representatives, prescribing
on the difference the rational character heights of the original move. -/
theorem representatives (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : t.Position v') (hw : s.Position w')
    (htv : ∀ a : R, ¬ ringChar k ∣ (v' (D.datum.root a)).den)
    (htw : ∀ a : R, ¬ ringChar k ∣ (w' (D.datum.root a)).den)
    (hc : ∀ χ, ¬ ringChar k ∣ ((w - v) (LeviHeight.restrict C.p C.L χ)).den) :
    ∃ x y, t.Position x ∧ s.Position y ∧ TamePoint (ringChar k) x ∧ TamePoint (ringChar k) y ∧
      (∀ a : R, x (D.datum.root a) = v' (D.datum.root a)) ∧
      (∀ a : R, y (D.datum.root a) = w' (D.datum.root a)) ∧ SameHeight C v w x y := by
  obtain ⟨x, hx, hxr⟩ := exists_tamePoint_of_tame_roots hp hr htv
  let δ := ((w - v) - (w' - v')).toAddMonoidHom.comp (LeviHeight.restrict C.p C.L)
  obtain ⟨c, hcr, -, hcc⟩ := restrictedHeightStatement t ht _ _ (Chart.Restricts.refl C) δ
  let u := (w' - v') + c
  have hur (a : R) : u (D.datum.root a) = w' (D.datum.root a) - v' (D.datum.root a) := by
    simp [u, hcr]
  have huc (χ) : u (LeviHeight.restrict C.p C.L χ) = (w - v) (LeviHeight.restrict C.p C.L χ) := by
    rw [show u = (w' - v') + c from rfl, LinearMap.add_apply, hcc]
    change (w' - v') _ + ((w - v) _ - (w' - v') _) = _
    abel
  obtain ⟨z, hz, hzr, hzc⟩ := facetTameRepresentative hp hr C u
    (fun a => by rw [hur]; exact primeDen_sub hp.1 (htw a) (htv a))
    (fun χ => by rw [huc]; exact hc χ)
  have hyr (a : R) : (x + z) (D.datum.root a) = w' (D.datum.root a) := by
    rw [LinearMap.add_apply, hxr, hzr, hur, add_sub_cancel]
  exact ⟨x, x + z, fun τ a => by rw [hxr, hxr, hv τ a], fun τ a => by rw [hyr, hyr, hw τ a],
    hx, fun χ => primeDen_add hp.1 (hx χ) (hz χ), hxr, hyr,
    fun χ => by rw [add_sub_cancel_left, hzc, huc]⟩

end Langlands.Endoscopy.Weighted.Facet.Move
