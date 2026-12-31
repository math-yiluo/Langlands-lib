import Langlands.Endoscopy.Weighted.FacetBernsteinLabels
import Langlands.Endoscopy.Weighted.FacetBernsteinLength
import Langlands.Endoscopy.Weighted.FacetBernsteinSpan
import Langlands.Endoscopy.Weighted.FacetHeckeTranslationRays
import Langlands.Endoscopy.Weighted.FacetIwahoriFactors

/-! # Contraction along an adapted direction and parabolic cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter Shimura Bernstein
open scoped _root_.Topology CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}

local notation "W₀" => t.iwahoriWeyl v₀
local notation "G₀" => rationalPoints C.G

omit [Finite k] in
private theorem translation_inv {a : W₀} {l : ToralPoint D ℚ} (ha : t.IsTranslation a l) :
    t.IsTranslation (a⁻¹ : W₀) (-l) := by
  intro v hv
  have h : v = (a⁻¹).val v + l := (a.val.apply_symm_apply v).symm.trans
    (ha _ (Transport.position_iwahoriWeyl a⁻¹ hv))
  exact (eq_sub_iff_add_eq.mpr h.symm).trans (sub_eq_add_neg _ _)

theorem Chart.Lifts.pow {b : W₀} {g : G₀} (hg : C.Lifts t b g) (N : ℕ) :
    C.Lifts t (b ^ N : W₀) (g ^ N) := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero]
    exact fun v _ => Chart.carries_self_iff.mpr (C.fixer v).one_mem
  | succ N ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hg

variable [TopologicalSpace (rationalPoints C.G)] [IsTopologicalGroup (rationalPoints C.G)]
  {K : CompactOpenLevel (rationalPoints C.G)} {c : rationalPoints C.G → t.iwahoriWeyl v₀}
  {P₀ M U : Subgroup (rationalPoints C.G)}
  {b : t.iwahoriWeyl v₀} {d : ToralPoint D ℚ} {g : rationalPoints C.G}

/-- In a finite union of compact translates one finds a point with bounded
conjugates. Choosing the representatives in translation times spherical order
puts the translation in the parabolic on the left. -/
theorem Chart.Realizes.bernstein_cover (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hc : Labels K c) (hlabel : ∀ (n : W₀) x, C.Lifts t n x → c x = n)
    (hg : C.Lifts t b g⁻¹)
    (hfin : ∀ n, ∃ E : Set (W₀), E.Finite ∧ ∀ x y, c y = n → ∃ m ∈ E, c (x * y) = c x * m)
    (htr : ∀ (n : W₀) l, t.IsTranslation n l → ∃ x ∈ P₀, C.Lifts t n x)
    (hp : ∀ E : Set (G₀), IsCompact E → (∀ᶠ N : ℕ in atTop, ∃ x ∈ E, g ^ N * x * (g ^ N)⁻¹ ∈ K.subgroup) →
      ∃ x ∈ E, x ∈ P₀)
    (σ : t.Spherical v₀ → G₀) (hσ : ∀ w, C.Lifts t w.val (σ w)) (x : G₀) :
    ∃ p ∈ P₀, ∃ w, ∃ z ∈ K.subgroup, x = p * (σ w)⁻¹ * z := by
  have hr (n : W₀) : ∃ y, C.Lifts t n y ∧ ∃ p ∈ P₀, ∃ w, y = p * (σ w)⁻¹ := by
    obtain ⟨a, m, ha, hn, hm⟩ := ht.translation_mul_spherical h₀ n
    obtain ⟨p, hpm, hp'⟩ := htr a _ ha
    let w : t.Spherical v₀ := ⟨m⁻¹, m.val.symm_apply_eq.mpr hm.symm⟩
    have hw : C.Lifts t m (σ w)⁻¹ := by
      have hh := (hσ w).inv
      change C.Lifts t ((m⁻¹ : W₀)⁻¹ : W₀) _ at hh
      rwa [inv_inv] at hh
    exact ⟨_, hn.symm ▸ hp'.mul hw, p, hpm, w, rfl⟩
  choose r hr hr' using hr
  have hd (N : ℕ) : C.Lifts t ((b ^ N)⁻¹ : W₀) (g ^ N) := by
    simpa only [inv_pow, inv_inv] using (hg.pow N).inv
  have hprod (N : ℕ) (m : W₀) : c (g ^ N * r m) = c (g ^ N) * m := by
    rw [hlabel _ _ ((hd N).mul (hr m)), hlabel _ _ (hd N)]
  obtain ⟨p, hp', n, z, hz, he⟩ := hc.cover r (fun N => g ^ N) hprod hfin hp x
  obtain ⟨p', hp'', w, hw⟩ := hr' n
  exact ⟨p * p', P₀.mul_mem hp' hp'', w, z, hz, by rw [he, hw, ← mul_assoc p p']⟩

/-- For an antidominant power followed by a translation, the inverse is eventually
dominant. This allows the two length comparisons in the intermediate coset argument. -/
theorem Chart.Realizes.bernstein_unique (ht : C.Realizes t) (h₀ : t.Position v₀)
    (ha : t.Adapted v₀ c₀ q) (hL : ∀ n : W₀, ∃ x, C.Lifts t n x)
    (hc : Labels K c) (hlabel : ∀ (n : W₀) x, C.Lifts t n x → c x = n)
    (h1 : c 1 = 1) (hinv : ∀ n : W₀, t.length c₀ ↑n⁻¹ = t.length c₀ n)
    (hred : ∀ x y, t.length c₀ ↑(c x * c y) = t.length c₀ (c x) + t.length c₀ (c y) →
      c (x * y) = c x * c y ∧ ∀ z, c z = c x → c (z⁻¹ * (x * y)) = c y → x⁻¹ * z ∈ K.subgroup)
    (hU : ∀ u ∈ U, (c u).val v₀ = v₀)
    (hM : ∀ m ∈ M, C.Lifts t (c m) m ∧ ∃ l, t.IsTranslation (c m) l)
    (hp : ∀ p ∈ P₀, ∃ m ∈ M, Tendsto (fun N : ℕ => g ^ N * p * (g ^ N)⁻¹) atTop (𝓝 m))
    (hg : C.Lifts t b g⁻¹) (hb : t.IsTranslation b d)
    (hd : ∀ a : R, 0 < (c₀ - v₀) (D.datum.root a) → 0 < d (D.datum.root a))
    {a : G₀} {n : W₀} {l : ToralPoint D ℚ} (hLift : C.Lifts t n a)
    (hn : t.IsTranslation n l) (hl : Dominant R v₀ c₀ l)
    (u : G₀) (hu : u ∈ U) (hcell : ∃ p ∈ P₀, ∃ z ∈ K.subgroup, u * a = p * z) :
    u ∈ K.subgroup ∧ a⁻¹ * u * a ∈ K.subgroup := by
  let L := fun n : W₀ => t.length c₀ n
  let R' := fun n : W₀ => ∃ l, t.IsTranslation n l
  have hi (x y : W₀) (h : L (y⁻¹ * x⁻¹) = L y⁻¹ + L x⁻¹) : L (x * y) = L x + L y := by
    unfold L at *
    rwa [← mul_inv_rev, hinv, hinv, hinv, add_comm] at h
  have hD (N : ℕ) : C.Lifts t ((b ^ N)⁻¹ : W₀) (g ^ N) := by
    simpa only [inv_pow, inv_inv] using (hg.pow N).inv
  have hm (m : G₀) (h : m ∈ M) (N : ℕ) : c (m * g ^ N) = c (g ^ N) * c m := by
    obtain ⟨hm, j, hj⟩ := hM m h
    rw [hlabel _ _ (hm.mul (hD N)), hlabel _ _ (hD N)]
    apply t.positionAction_injective v₀
    apply Equiv.ext
    intro v
    apply Subtype.ext
    have ht' := translation_inv (Transport.translation_pow hb N)
    change (c m).val (((b ^ N)⁻¹ : W₀).val v.val) = ((b ^ N)⁻¹ : W₀).val ((c m).val v.val)
    rw [hj _ (Transport.position_iwahoriWeyl _ v.property),
      ht' _ (Transport.position_iwahoriWeyl _ v.property), hj _ v.property, ht' _ v.property]
    abel
  have hs (x : G₀) (hx : x ∈ U) (N : ℕ) : c (g ^ N * x) = c (g ^ N) * c x := by
    apply (hred _ _ ?_).1
    apply hi
    rw [hlabel _ _ (hD N), inv_inv]
    let w : t.Spherical v₀ := ⟨(c x)⁻¹, (c x).val.symm_apply_eq.mpr (hU x hx).symm⟩
    apply ht.length_spherical_mul h₀ ha hL w _ _ (Transport.translation_pow hb N)
    intro j hj hpos
    rw [LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hd ⟨j, hj⟩ hpos).le
  have hca := hlabel _ _ hLift
  refine hc.translation_unique (len := L) h1 (fun N => g ^ N) R'
    (hc.eventually_parabolic _ R' (fun m h => (hM m h).2) hm hp) hs hred a
    (by rw [hlabel _ _ hLift.inv, hca]) ?_ ?_ ?_ u hu hcell
  · rintro x hx m ⟨j, hj⟩ he
    rw [hca] at he
    have htr (v) (hv : t.Position v) : (c x).val v = v + (-l + j) := by
      rw [he]
      change m.val ((n⁻¹ : W₀).val v) = _
      rw [hj _ (Transport.position_iwahoriWeyl n⁻¹ hv), translation_inv hn v hv, add_assoc]
    have hz := htr v₀ h₀
    rw [hU x hx, eq_comm, add_eq_left] at hz
    apply t.positionAction_injective v₀
    apply Equiv.ext
    intro v
    exact Subtype.ext (show (c x).val v.val = v.val by
      simpa only [hz, add_zero] using htr v.val v.property)
  · rintro m ⟨j, hj⟩
    filter_upwards [Transport.eventually_dominant_shift hd (-j)] with N hN
    apply hi
    rw [hca, hlabel _ _ (hD N), inv_inv, mul_inv_rev, inv_inv]
    have htr : t.IsTranslation (m⁻¹ * b ^ N : W₀) (-j + N • d) := by
      intro v hv
      change (m⁻¹ : W₀).val ((b ^ N : W₀).val v) = _
      rw [translation_inv hj _ (Transport.position_iwahoriWeyl _ hv), Transport.translation_pow hb N v hv,
        add_assoc, add_comm (N • d)]
    exact ht.length_dominant_mul h₀ ha hL _ _ _ _ hn htr hl hN
  · intro N
    rw [hlabel _ _ ((hD N).mul hLift), hlabel _ _ (hD N), hca]

end Langlands.Endoscopy.Weighted.Facet
