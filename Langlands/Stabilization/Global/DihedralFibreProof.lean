import Langlands.Stabilization.Global.DihedralFibre
import Mathlib.FieldTheory.Galois.Infinite

/-! # Recovery of the quadratic field and character from the ambient class -/

noncomputable section
set_option autoImplicit false
open Filter Langlands.Global Langlands.GaloisRepresentation
open scoped Classical

namespace Langlands.Stabilization.Global
namespace Dihedral
universe w
variable {F : Type} [Field F] [NumberField F] {K : Type w} [Field K]
  {X : HeckeStage F} {D : Type} {B : HeckeSystem X D} {S : Finset (FinitePlace F)}
  {E L : IntermediateField F (AlgebraicClosure F)}
  {χ ψ : Gal(AlgebraicClosure F/F) → Kˣ}

private def rootSum (x : Kˣ) : K := 1 + x.val + (x⁻¹).val

private theorem rootSum_eq {x y : Kˣ} (h : rootSum x = rootSum y) : x = y ∨ x = y⁻¹ := by
  unfold rootSum at h
  have hxy : (x.val - y.val) * (x.val - (y⁻¹).val) = 0 := by
    linear_combination x.val * h - x.mul_inv + y.mul_inv
  exact (mul_eq_zero.mp hxy).imp (fun a => Units.ext (sub_eq_zero.mp a))
    (fun a => Units.ext (sub_eq_zero.mp a))

private def adTrace (E : IntermediateField F (AlgebraicClosure F))
    (χ : Gal(AlgebraicClosure F/F) → Kˣ) (x : Gal(AlgebraicClosure F/F)) : K :=
  if x ∈ E.fixingSubgroup then rootSum (χ x) else -1

private theorem subgroup_index (h : Module.finrank F E = 2) : E.fixingSubgroup.index = 2 := by
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index, h]

variable [TopologicalSpace K]

private theorem field_eq (hE : Module.finrank F E = 2) (hL : Module.finrank F L = 2)
    (hχ : CharacterOn E χ) (reg : χ ≠ χ⁻¹) (eq : adTrace E χ = adTrace L ψ) : E = L := by
  have le : E.fixingSubgroup ≤ L.fixingSubgroup := by
    by_contra h
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h
    have neg : ∀ x ∈ E.fixingSubgroup, x ∉ L.fixingSubgroup → χ x = -1 := by
      intro x hx hx'
      have he := congrFun eq x
      simp only [adTrace, hx, hx', ↓reduceIte] at he
      have hh : rootSum (χ x) = rootSum (-1) := he.trans (by simp [rootSum])
      rcases rootSum_eq hh with hn | hn
      · exact hn
      · simpa using hn
    apply reg
    funext x
    change χ x = (χ x)⁻¹
    by_cases hx : x ∈ E.fixingSubgroup
    · by_cases hx' : x ∈ L.fixingSubgroup
      · have nxy : x * y ∉ L.fixingSubgroup := fun m => hy' ((L.fixingSubgroup.mul_mem_cancel_left hx').mp m)
        have hxy := neg (x * y) (E.fixingSubgroup.mul_mem hx hy) nxy
        rw [hχ.mul x hx y hy, ← neg y hy hy'] at hxy
        have hx1 := mul_right_cancel (hxy.trans (one_mul (χ y)).symm)
        rw [hx1, inv_one]
      · simp [neg x hx hx']
    · simp [hχ.outside x hx]
  let : L.fixingSubgroup.FiniteIndex := ⟨by rw [subgroup_index hL]; decide⟩
  have he := Subgroup.eq_of_index_dvd_index le (by rw [subgroup_index hE, subgroup_index hL])
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, he, InfiniteGalois.fixedField_fixingSubgroup]

omit [NumberField F] in
private theorem character_eq (hχ : CharacterOn E χ) (hψ : CharacterOn E ψ)
    (eq : adTrace E χ = adTrace E ψ) : ψ = χ ∨ ψ = χ⁻¹ := by
  have point (x) (hx : x ∈ E.fixingSubgroup) : ψ x = χ x ∨ ψ x = (χ x)⁻¹ := by
    apply rootSum_eq
    simpa only [adTrace, hx, ↓reduceIte] using congrFun eq.symm x
  by_cases h : ψ = χ
  · exact Or.inl h
  right
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h
  have ymem : y ∈ E.fixingSubgroup := by
    by_contra m
    exact hy ((hψ.outside y m).trans (hχ.outside y m).symm)
  have hyinv := (point y ymem).resolve_left hy
  funext x
  change ψ x = (χ x)⁻¹
  by_cases m : x ∈ E.fixingSubgroup
  · rcases point x m with hx | hx
    · have p := point (x*y) (E.fixingSubgroup.mul_mem m ymem)
      rw [hψ.mul x m y ymem, hχ.mul x m y ymem, mul_inv] at p
      rcases p with p | p
      · rw [hx] at p
        exact (hy (mul_left_cancel p)).elim
      · rw [hyinv] at p
        exact mul_right_cancel p
    · exact hx
  · simp [hψ.outside x m, hχ.outside x m]

private theorem trace_conj (hE : Module.finrank F E = 2) (hχ : CharacterOn E χ)
    (x s : Gal(AlgebraicClosure F/F)) : adTrace E χ (s*x*s⁻¹) = adTrace E χ x := by
  have hn := Subgroup.normal_of_index_eq_two (subgroup_index hE)
  have hi : s * x * s⁻¹ ∈ E.fixingSubgroup ↔ x ∈ E.fixingSubgroup := by
    refine ⟨fun m => ?_, fun m => hn.conj_mem x m s⟩
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
      hn.conj_mem _ m s⁻¹
  unfold adTrace
  simp only [hi]
  split_ifs with hx
  · by_cases hs : s ∈ E.fixingSubgroup
    · have hs1 := hχ.mul s hs s⁻¹ (E.fixingSubgroup.inv_mem hs)
      have he := hχ.mul 1 E.fixingSubgroup.one_mem 1 E.fixingSubgroup.one_mem
      rw [mul_one] at he
      have h1 := mul_right_cancel ((one_mul (χ 1)).trans he)
      rw [mul_inv_cancel, ← h1] at hs1
      rw [hχ.mul _ (E.fixingSubgroup.mul_mem hs hx) _ (E.fixingSubgroup.inv_mem hs),
        hχ.mul s hs x hx, mul_comm (χ s), mul_assoc, ← hs1, mul_one]
    · rw [hχ.conjugate x hx s hs]
      simp only [rootSum, inv_inv]
      ring
  · rfl

omit [NumberField F] in
private theorem trace_continuous [IsTopologicalRing K] (hE : Module.finrank F E = 2)
    (hχ : CharacterOn E χ) : Continuous (adTrace E χ) := by
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have ho : IsClopen {x | x ∈ E.fixingSubgroup} :=
    ⟨E.fixingSubgroup_isClosed, E.fixingSubgroup_isOpen⟩
  unfold adTrace rootSum
  apply Continuous.if _ _ continuous_const
  · intro x hx
    rw [ho.frontier_eq] at hx
    exact False.elim hx
  · exact (continuous_const.add (Units.continuous_val.comp hχ.continuous)).add
      (Units.continuous_coe_inv.comp hχ.continuous)

variable {Q : QuadraticCoordinates B S} {ι : K →+* ℂ} {d e : D} {c : Class X}

omit [TopologicalSpace K] in
private theorem reads_unique (hd : d ∈ B.active S) {a b : Class (B.Y d)}
    (ha : Q.Reads ι d a χ) (hb : Q.Reads ι d b χ) : a = b := by
  obtain ⟨U, x, _, h⟩ := a.property
  obtain ⟨V, y, _, k⟩ := b.property
  apply Subtype.ext
  rw [← h, ← k]
  apply Quotient.sound
  change ∀ᶠ v in cofinite, ∀ hu : v ∉ U, ∀ hv : v ∉ V, x.value v hu = y.value v hv
  filter_upwards [ha U x h, hb V y k, Q.injective d hd] with v r s j hu hv
  exact j ((r hu).trans (s hv).symm)

omit [TopologicalSpace K] in
private theorem reads_adjoint (hd : d ∈ B.active S) {a : Class (B.Y d)}
    (ha : Q.Reads ι d a χ) (rel : (B.M d).T.Related a c)
    {V : Finset (FinitePlace F)} (z : X.U.Family V) (hz : z.toClass = c.val) :
    ∀ᶠ v in cofinite, ∀ hv : v ∉ V,
      Q.adjoint v (z.value v hv) = ι (adTrace (Q.field d) χ (globalGeometricFrobenius v)) := by
  obtain ⟨U, W, x, y, hx, hy, hxy⟩ := rel
  have eq : ∀ᶠ v in cofinite, ∀ hw : v ∉ W, ∀ hv : v ∉ V, y.value v hw = z.value v hv :=
    Quotient.exact (hy.trans hz.symm)
  have out (A : Finset (FinitePlace F)) : ∀ᶠ v in cofinite, v ∉ A :=
    A.finite_toSet.compl_mem_cofinite
  filter_upwards [ha U x hx, Q.matching d hd, hxy, eq, out U, out W, out (B.M d).T.bad]
    with v r m h k hu hw good hv
  rw [← k hw hv, m good _ _ (h good hu hw), r hu]
  unfold adTrace
  split_ifs with h₁ h₂ h₃
  · simp [rootSum, Units.val_inv_eq_inv_val]
  · exact (h₂ h₁).elim
  · exact (h₁ h₃).elim
  · simp

private theorem trace_eq [IsTopologicalRing K] [T2Space K] (he : e ∈ B.active S)
    (hd : d ∈ B.active S) {a : Class (B.Y e)} {b : Class (B.Y d)}
    (hχ : CharacterOn (Q.field e) χ) (hψ : CharacterOn (Q.field d) ψ)
    (ha : Q.Reads ι e a χ) (hb : Q.Reads ι d b ψ)
    (r : (B.M e).T.Related a c) (s : (B.M d).T.Related b c) :
    adTrace (Q.field e) χ = adTrace (Q.field d) ψ := by
  obtain ⟨V, z, _, hz⟩ := c.property
  have h : ∀ᶠ v in cofinite, adTrace (Q.field e) χ (globalGeometricFrobenius v) =
      adTrace (Q.field d) ψ (globalGeometricFrobenius v) := by
    have out : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
    filter_upwards [reads_adjoint he ha r z hz, reads_adjoint hd hb s z hz, out] with v m n hv
    exact ι.injective ((m hv).symm.trans (n hv))
  have bad := Filter.mem_cofinite.mp h
  have dense := dense_conjugates_globalGeometricFrobenius_degreeOne bad.toFinset
  funext g
  refine Set.EqOn.closure ?_ (trace_continuous (Q.degree e he) hχ)
    (trace_continuous (Q.degree d hd) hψ) (dense g)
  rintro _ ⟨v, hv, _, t, rfl⟩
  refine (trace_conj (Q.degree e he) hχ (globalGeometricFrobenius v) t).trans
    (Eq.trans ?_ (trace_conj (Q.degree d hd) hψ (globalGeometricFrobenius v) t).symm)
  exact of_not_not fun hne => hv (bad.mem_toFinset.mpr hne)

end Dihedral

open Dihedral in
theorem dihedralFibre : DihedralFibreStatement := by
  intro F _ _ X D B e c P S Q he hE K _ _ _ _ ι χ hχ hr hi
  rw [← hE] at hχ
  have reg : χ ≠ χ⁻¹ := fun eq => P.distinct (reads_unique he hr (eq.symm ▸ hi))
  have unique : ∀ d ∈ B.active S, ∀ a, (B.M d).T.Related a c → ∀ ψ,
      CharacterOn (Q.field d) ψ → Q.Reads ι d a ψ → d = e ∧ (ψ = χ ∨ ψ = χ⁻¹) := by
    intro d hd a rel ψ hψ h
    have tr := trace_eq he hd hχ hψ hr h P.image rel
    have de : d = e := Q.separates hd he (field_eq (Q.degree e he) (Q.degree d hd) hχ reg tr).symm
    subst d
    exact ⟨rfl, character_eq hχ hψ tr⟩
  refine ⟨reg, unique, ?_⟩
  intro T ht
  refine ⟨he, ?_, ?_⟩
  · intro a rel h
    obtain ⟨ψ, hψ, r⟩ := ht e he a rel h
    rcases (unique e he a rel ψ hψ r).2 with rfl | eψ
    · exact Or.inl (reads_unique he r hr)
    · rw [eψ] at r
      exact Or.inr (reads_unique he r hi)
  · intro d hd ne a rel g
    by_contra hn
    obtain ⟨ψ, hψ, r⟩ := ht d hd a rel ⟨g, hn⟩
    exact ne (unique d hd a rel ψ hψ r).1

end Langlands.Stabilization.Global
