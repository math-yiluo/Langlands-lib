import Langlands.Endoscopy.Real.ProductRealFullOrbit

/-! # Ordinary torus cocycles of special conjugators of elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (full special)

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z r : PairSigns m} {e : Chart d z}
  (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) {a : Torus s} {δ : full m d} {b : Points m}

/-- The real target has a complex special conjugator `g` from the reference
rotation with `g⁻¹ σ(g)` equal to the rotation by `b`. -/
def IsRotationInvariant (a : Torus s) (δ : full m d) (b : Points m) : Prop :=
  ∃ (y : full m (complexUnit d)) (g : special m (complexUnit d)), ExtendsReal y δ ∧
    g.val * chartRotation hn E (coords a) = y * g.val ∧ E.HasCocycle g.val b

/-- The conjugators to a marked rotation form a torsor under the reference torus. -/
theorem rotation_conjugator_iff {f : Chart d r} (B : ComplexChart f) (hB : E.Stable B)
    (ha : StrongRotation (coords a)) (g : special m (complexUnit d)) :
    g.val * chartRotation hn E (coords a) = chartRotation hn B (coords a) * g.val ↔
      ∃! u : Points m, g.val = E.transition B * E.rotate u := by
  have ht : E.transition B * chartRotation hn E (coords a) =
      chartRotation hn B (coords a) * E.transition B := E.transition_intertwines B _
  constructor
  · intro hg
    have hd : E.transition B ∈ special m (complexUnit d) :=
      (realEllipticStable.stable_iff E B).mp hB
    let k : special m (complexUnit d) := ⟨(E.transition B)⁻¹ * g.val,
      (special m _).mul_mem ((special m _).inv_mem hd) g.property⟩
    have hk : E.transition B * k.val = g.val := mul_inv_cancel_left _ _
    obtain ⟨u,hu⟩ := (rotation_centralizer_iff hn E ha k).mp (by
      apply mul_left_cancel (a := E.transition B)
      rw [← mul_assoc,hk,← mul_assoc,ht,mul_assoc,hk,hg])
    refine ⟨u,hk.symm.trans (congrArg (E.transition B * ·) hu.symm),fun v hv => E.rotate_injective ?_⟩
    rw [hu]
    exact mul_left_cancel (hv.symm.trans hk.symm)
  · rintro ⟨u,hu,_⟩
    rw [hu,mul_assoc,show E.rotate u * chartRotation hn E (coords a) =
      chartRotation hn E (coords a) * E.rotate u from (Commute.all _ _).map E.rotate,
      ← mul_assoc,ht,mul_assoc]

variable {hn E}

theorem IsRotationInvariant.cycle (h : IsRotationInvariant hn E a δ b) : b * sigma m b = 1 := by
  obtain ⟨_,_,_,_,hb⟩ := h
  exact hb.cycle

theorem IsRotationInvariant.geometric (h : IsRotationInvariant hn E a δ b) :
    GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ := by
  obtain ⟨y,g,hy,hg,_⟩ := h
  exact ⟨_,y,E.rotate_real _,hy,g,hg⟩

/-- All representatives of the invariant of a marked point, including the
change by an arbitrary torus coboundary. -/
theorem RotationMark.invariant_iff (h : RotationMark hn E a δ r) (ha : StrongRotation (coords a)) :
    IsRotationInvariant hn E a δ b ↔ ∃ u, b = ellipticSigns m (r / z) * (sigma m u / u) := by
  obtain ⟨f,B,hB,rfl⟩ := h
  constructor
  · rintro ⟨y,g,hy,hg,hb⟩
    have he : y = chartRotation hn B (coords a) := hy.eq (B.rotate_real _)
    rw [he] at hg
    obtain ⟨u,hu,_⟩ := (rotation_conjugator_iff hn E B hB ha g).mp hg
    rw [hu] at hb
    exact ⟨u,E.cocycle_unique hb (E.cocycle_formula B u)⟩
  · rintro ⟨u,rfl⟩
    have hd : E.transition B ∈ special m (complexUnit d) :=
      (realEllipticStable.stable_iff E B).mp hB
    let g : special m (complexUnit d) := ⟨_, (special m _).mul_mem hd (E.rotate_special u)⟩
    refine ⟨_,g,B.rotate_real _,(rotation_conjugator_iff hn E B hB ha g).mpr ?_,
      E.cocycle_formula B u⟩
    exact ⟨u,rfl,fun _ hv => E.rotate_injective (mul_left_cancel hv.symm)⟩

/-- The invariant computed from plane signs, without a chart assumption on the target. -/
theorem isRotationInvariant_iff (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ha : StrongRotation (coords a)) : IsRotationInvariant hn E a δ b ↔
      ∃ r, RotationMark hn E a δ r ∧ ∃ u, b = ellipticSigns m (r / z) * (sigma m u / u) := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E ha h.geometric
    exact ⟨r,hr,(hr.invariant_iff ha).mp h⟩
  · rintro ⟨r,hr,h⟩
    exact (hr.invariant_iff ha).mpr h

theorem exists_isRotationInvariant_iff (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ha : StrongRotation (coords a)) : (∃ δ, IsRotationInvariant hn E a δ b) ↔
      ∃ r, positivePlanes r = positivePlanes z ∧ ∃ u, b = ellipticSigns m (r / z) * (sigma m u / u) := by
  constructor
  · rintro ⟨δ,hδ⟩
    obtain ⟨r,hr,h⟩ := (isRotationInvariant_iff hn E ha).mp hδ
    exact ⟨r,hr.signature,h⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨δ,hδ⟩ := exists_rotationMark hn E a hr
    exact ⟨δ,(hδ.invariant_iff ha).mpr h⟩

/-- At a fixed signature the possible representatives detect the entire real class. -/
theorem IsRotationInvariant.conjugate_iff {γ : full m d} {c : Points m}
    (hδ : IsRotationInvariant hn E a δ b) (hγ : IsRotationInvariant hn E a γ c)
    (ha : StrongRotation (coords a)) :
    SOConjugate δ γ ↔ ∃ t, b / c = sigma m t / t := by
  obtain ⟨r,hr,u,hb⟩ := (isRotationInvariant_iff hn E ha).mp hδ
  obtain ⟨q,hq,v,hc⟩ := (isRotationInvariant_iff hn E ha).mp hγ
  rw [hr.conjugate_iff ha.1 hq,hb,hc,mul_div_mul_comm,← map_div,div_div_div_cancel_right,
    div_div_div_comm (sigma m u),← map_div]
  constructor
  · rintro rfl
    exact ⟨u / v,by rw [div_self',map_one,one_mul]⟩
  · rintro ⟨t,ht⟩
    let w := sigma m (t / (u / v))
    have he : ellipticSigns m (r / q) = w / sigma m w := by
      unfold w
      rw [sigma_sigma,map_div (sigma m),div_div_div_comm (sigma m t)]
      rw [← ht,mul_div_cancel_right]
    apply div_eq_one.mp
    funext i
    have hp := boundary_pos w i
    change 0 < (↑((w / sigma m w) i) : ℂ).re at hp
    rw [← he] at hp
    change 0 < ((((r / q) i : ℤˣ) : ℤ) : ℂ).re at hp
    rcases Int.units_eq_one_or ((r / q) i) with hi | hi
    · exact hi
    · norm_num [hi] at hp

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
