import Langlands.Stabilization.Elliptic.AdelicTorusLocal

/-! # Localization of torus cocycles over the geometric adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic

open Global GroupScheme GroupScheme.TorusPointsTensorGalois Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace AdelicLocalization

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (p : Pl F)

private theorem class_one (z : LCoc F T p) (hz : IsLocallyConstant z.val) :
    lcClass z hz = 1 ↔ ∃ x : LP F T p, ∀ τ, z.val τ = x * (τ • x)⁻¹ := by
  let u : LCoc F T p := ⟨1, fun σ τ => by simp⟩
  constructor
  · intro h
    have he : Quotient.mk (TwistedConjugacy.cohomologySetoid _ _) z = Quotient.mk _ u :=
      congrArg Subtype.val h
    obtain ⟨x, hx⟩ := Quotient.exact he
    refine ⟨x, fun τ => ?_⟩
    have ht : 1 = x⁻¹ * z.val τ * τ • x := hx τ
    calc
      _ = x * (x⁻¹ * z.val τ * τ • x) * (τ • x)⁻¹ := by group
      _ = _ := by rw [← ht, mul_one]
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    change Quotient.mk (TwistedConjugacy.cohomologySetoid _ _) z = Quotient.mk _ u
    apply Quotient.sound
    refine ⟨x, fun τ => ?_⟩
    change 1 = x⁻¹ * z.val τ * τ • x
    rw [hx]
    group

private theorem complex_trivial (w : NumberField.InfinitePlace F) (hw : ¬w.IsReal)
    (z : LCoc F T (.inr w)) :
    ∃ x : LP F T (.inr w), ∀ τ, z.val τ = x * (τ • x)⁻¹ := by
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw)
  let : IsAlgClosed w.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
    e.toRingHom (IsAlgClosed.splits _) (fun x _ => e.surjective x)⟩
  refine ⟨1, fun τ => ?_⟩
  have hτ : τ = 1 := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨a, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := w.Completion) (K := AlgebraicClosure w.Completion)).2 y
    exact τ.commutes a
  have h1 := z.property 1 1
  rw [one_mul, one_smul] at h1
  rw [hτ, smul_one, inv_one, mul_one]
  exact mul_eq_left.mp h1.symm

private theorem trivial_from_components (E : Level F) (b : Gal(E/F) → AP F E T)
    (hb : FinCoc F E T b)
    (hf : ∀ v c, IsFiniteComponent F T v (inflate F E T b) c → c = 1)
    (hr : ∀ w c, IsRealComponent F T w (inflate F E T b) c → c = 1) :
    ∃ x : LP F T p, ∀ τ, loc F E T b p τ = x * (τ • x)⁻¹ := by
  let z : LCoc F T p := ⟨loc F E T b p, loc_cocycle F E T b hb p⟩
  have hz : IsLocallyConstant z.val := (d_lc F E p).comp (fun g => proj F E T p 1 (b g))
  have hc : IsLocalComponent F (K F p) T (project F p) (emb F p)
      (inflate F E T b) (lcClass z hz) :=
    ⟨z, hz, rfl, fun τ => (absProj_inflate F E T b p τ).symm⟩
  change ∃ x : LP F T p, ∀ τ, z.val τ = x * (τ • x)⁻¹
  cases p with
  | inl v => exact (class_one F T _ z hz).mp (hf v _ hc)
  | inr w =>
    by_cases hw : w.IsReal
    · exact (class_one F T _ z hz).mp (hr ⟨w, hw⟩ _ hc)
    · exact complex_trivial F T w hw z

end AdelicLocalization

open AdelicLocalization

/-- Localization of first cohomology for tori over the geometric adeles. -/
theorem adelicTorusLocalization : AdelicTorusLocalizationStatement := by
  classical
  intro F _ _ T hT
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨E, hs, a, ha, rfl⟩ := finite_level F T hT b hb
    have : NumberField E := NumberField.of_module_finite F E
    have hfin := eventually_cofinite.mp (loc_eventually_trivial F E T hs a ha)
    refine ⟨hfin.toFinset, fun v hv c hc => ?_⟩
    obtain ⟨z, hz, rfl, he⟩ := hc
    have hex : ∃ x ∈ integral F E T hs v,
        ∀ τ, loc F E T a (.inl v) τ = x * (τ • x)⁻¹ := by
      by_contra hn
      exact hv (hfin.mem_toFinset.mpr hn)
    obtain ⟨x, _, hx⟩ := hex
    exact (class_one F T (.inl v) z hz).mpr ⟨x, fun τ =>
      (he τ).trans ((absProj_inflate F E T a (.inl v) τ).trans (hx τ))⟩
  · intro b hb hf hr
    obtain ⟨E, hs, a, ha, rfl⟩ := finite_level F T hT b hb
    have : NumberField E := NumberField.of_module_finite F E
    obtain ⟨t, ht⟩ := fin_injective F E T hs a ha
      (fun p => trivial_from_components F T p E a ha hf hr)
    refine ⟨up F E T t, fun σ => ?_⟩
    change up F E T (a (res F E σ)) = up F E T t * (conj F (AC F) T σ (up F E T t))⁻¹
    rw [ht, map_mul, map_inv, conj_up]
  · intro S cF cR hS
    obtain ⟨E, _, hs⟩ := split_larger F T hT ⊥
    have : NumberField E := NumberField.of_module_finite F E
    let c : ∀ p, LH F T p
      | .inl v => cF v
      | .inr w => if h : w.IsReal then cR ⟨w, h⟩ else 1
    choose z hz hclass hf hone using fun p => adapted F E T p hT hs (c p)
    have hi : ∀ᶠ v in cofinite, ∀ σ, (z (.inl v)).val σ = 1 := by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
      exact hone (.inl v) (hS v hv)
    obtain ⟨a, ha, he⟩ := fin_surjective F E T hs (fun p => (z p).val)
      (fun p => (z p).property) hf hi
    have hc (p) : IsLocalComponent F (K F p) T (project F p) (emb F p)
        (inflate F E T a) (c p) :=
      ⟨z p, hz p, hclass p, fun σ => (he p σ).symm.trans (absProj_inflate F E T a p σ).symm⟩
    refine ⟨inflate F E T a, inflate_cocycle F T E a ha, fun v => hc (.inl v), fun w => ?_⟩
    have h : c (.inr w.val) = cR w := by simp [c, w.property]
    exact h ▸ hc (.inr w.val)

end Langlands.Stabilization.Elliptic
