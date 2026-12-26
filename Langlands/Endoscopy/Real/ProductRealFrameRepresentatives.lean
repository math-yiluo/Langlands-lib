import Langlands.Endoscopy.Real.ProductRealFrameOnto
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.CartanRootMultiplicity

/-! # Real representatives of a charted geometric orbit in a single frame -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (full Half det special)
open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z r : PairSigns m}
  {e : Chart d z} {f : Chart d r} {E : ComplexChart e} {B : ComplexChart f}
  {a : Torus s} {δ : full m d} {hn : s.NO = 2 * (m + 1)}

/-- All the planes, including the distinguished plane, may be reordered for
ordinary conjugacy. No inversion of a circle coordinate is needed. -/
theorem exists_planeOrder (hn : s.NO = 2 * (m + 1)) (h : positivePlanes r = positivePlanes z) :
    ∃ p : Equiv.Perm (Index s), planeSigns hn (p,fun _ => false) z = r := by
  let b : {i // r i = 1} ≃ {i // z i = 1} := Fintype.equivOfCardEq h
  let u := chamberOrder hn
  refine ⟨u.symm.trans (b.extendSubtype.trans u), ?_⟩
  funext i
  change z (u.symm (u (b.extendSubtype (u.symm (u i))))) = r i
  rw [u.symm_apply_apply,u.symm_apply_apply]
  by_cases hi : r i = 1
  · exact (b.extendSubtype_mem i hi).trans hi.symm
  · exact (Int.units_ne_iff_eq_neg.mp (b.extendSubtype_not_mem i hi)).trans
      (Int.units_ne_iff_eq_neg.mp hi).symm

private theorem planeChange_special (h : E.Stable B) (hn : s.NO = 2 * (m + 1)) (p : Move s) :
    planeChange hn B E p ∈ special m (complexUnit d) ↔ flips p = 1 := by
  have hr : E.Stable E := ⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩
  have hd := (realEllipticStable.stable_iff E E).mp hr
  rw [← E.transition_mul B E,map_mul,(realEllipticStable.stable_iff E B).mp h,mul_one] at hd
  change det m _ _ = 1 ↔ _
  rw [← Units.val_inj,planeChange_det,hd,Units.val_one,one_mul]

namespace Frame

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (F : Frame R 𝔥 P s)
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "H" => R.cartanSubgroup 𝔥

/-- Cartan points whose rotations in the fixed chart represent the given
real special orthogonal conjugacy class. -/
def rotationLifts (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hn : s.NO = 2 * (m + 1)) (e : Chart d z) (δ : full m d) : Set H :=
  {t | SOConjugate δ (F.realRotation hc ht hn e t).val}

theorem coords_toTorus (t : H) : coords (F.toTorus hc ht t) = F.values t :=
  funext fun _ => Units.ext rfl

theorem mem_rotationLifts_iff (ha : denominator (coords a) ≠ 0) (h : RotationMark hn E a δ r)
    (t : H) : t ∈ F.rotationLifts hc ht hn e δ ↔ ∃ p : Move s,
      flips p = 1 ∧ coords a = act p (F.values t) ∧ planeSigns hn p z = r := by
  obtain ⟨f,B,hB,rfl⟩ := h
  exact (real_conjugate_iff_planeMatch hn B E ha (B.rotate_real _)
    (F.extends_realRotation hc ht hn E t)).trans <| exists_congr fun p => by
      rw [RealPlaneMatch,planeChange_special hB]
      exact and_left_comm

theorem rotationLifts_nonempty (hind : LinearIndependent ℝ F.form)
    (ha : denominator (coords a) ≠ 0) (h : δ ∈ RotationOrbit hn E a) :
    (F.rotationLifts hc ht hn e δ).Nonempty := by
  obtain ⟨r,hr⟩ := mark_of_orbit ha h
  obtain ⟨p,hp⟩ := exists_planeOrder hn hr.signature
  obtain ⟨t,ht'⟩ := F.toTorus_surjective hc ht hind (a ∘ p.symm)
  refine ⟨t,(F.mem_rotationLifts_iff hc ht ha hr t).mpr
    ⟨(p,fun _ => false),by simp [flips],?_,hp⟩⟩
  rw [← F.coords_toTorus hc ht,ht']
  funext j
  simp [act,coords]

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)]

include hc ht hP in
theorem regular_iff_denominator (t : H) : R.IsRegular (t.val : G) ↔ denominator (F.values t) ≠ 0 := by
  refine ⟨F.denominator_values_ne hc ht hP t,fun h => ?_⟩
  rw [denominator_eq,← F.roots_values hc ht hP] at h
  have hh := ht.isThetaStableCartan
  apply isRegular_of_cartanRootCharacter_ne_one hc hh hP
    (fun _ => R.finrank_cartanRootSpace_eq_one hh) t
  intro α hα he
  have hu : R.cartanRootCharacter 𝔥 α t = 1 := Units.ext he
  have hne := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2 α hα
  simp [hu] at hne

include hP in
theorem regular_of_mem_rotationLifts (ha : denominator (coords a) ≠ 0)
    (h : δ ∈ RotationOrbit hn E a) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    R.IsRegular (t.val : G) := by
  obtain ⟨r,hr⟩ := mark_of_orbit ha h
  obtain ⟨p,_,he,_⟩ := (F.mem_rotationLifts_iff hc ht ha hr t).mp ht'
  rw [he,denominator_act] at ha
  exact (F.regular_iff_denominator hc ht hP t).mpr (mul_ne_zero_iff.mp ha).2

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
