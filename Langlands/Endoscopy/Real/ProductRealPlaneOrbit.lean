import Langlands.Endoscopy.Real.ProductRealMoveCocycle
import Langlands.Endoscopy.Real.RealEllipticOrbitProof

/-! # Real special orthogonal conjugacy of regular elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticCohomology
open EvenOrthogonal (Space Half full special pairing)

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}

/-- Extend a real isometry by complexifying the transported plane chart. -/
theorem ComplexChart.exists_extension (E : ComplexChart e) (n : full m d) :
    ∃ g : full m (complexUnit d), ExtendsReal g n := by
  obtain ⟨B⟩ := realEllipticComplexification m d z (e.conjugate n)
  refine ⟨E.transition B,fun x => ?_⟩
  simpa only [Chart.conjugate_transport] using E.transition_real B rfl x

open private pair_length sign_eq from Langlands.Endoscopy.Real.RealEllipticOrbitProof

/-- The sign of a plane is determined by the Hermitian length of any nonzero
vector it supports, without a simplicity hypothesis on the two eigenlines. -/
theorem ComplexChart.sign_of_support (E : ComplexChart e) (i : Half m) {x : Space m ℂ}
    (hx : x ≠ 0) (hsupp : ∀ k, k ≠ i → E.coord x k = 0) :
    ∃ r : ℝ, 0 < r ∧ (EvenOrthogonal.pairing m (complexUnit d) x (star x)).re = ((z i : ℤ) : ℝ) * r := by
  rw [← E.isometry,E.conjugation]
  exact pair_length _ i _ (fun h => hx (E.coord.map_eq_zero_iff.mp h)) hsupp

theorem ExtendsReal.plane_sign {z' : PairSigns m} {f : Chart d z'}
    (E : ComplexChart e) (B : ComplexChart f) {n : full m d} {g : full m (complexUnit d)}
    (hg : ExtendsReal g n) (i j : Half m) {x : Space m ℂ} (hx : x ≠ 0)
    (hi : ∀ k, k ≠ i → E.coord x k = 0) (hj : ∀ k, k ≠ j → B.coord (g.val x) k = 0) :
    z' j = z i := by
  obtain ⟨a,ha,he⟩ := E.sign_of_support i hx hi
  obtain ⟨b,hb,hf⟩ := B.sign_of_support j (fun he => hx (g.val.map_eq_zero_iff.mp he)) hj
  apply sign_eq hb ha
  rw [← hf,← he,hg.conjugation]
  exact congrArg Complex.re (g.property x (star x))

end EllipticPlanes

namespace ProductGlobalization.Cartan

open TorusCocycle

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z z' : PairSigns m} {e : Chart d z} {f : Chart d z'}
    (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (B : ComplexChart f) {p : Move s}
    {t u : Coordinates s} {g : full m (complexUnit d)} {n : full m d}

private theorem supported_of_eigen {a : ℂˣ} {x : Space m ℂ} (ht : denominator t ≠ 0)
    (hx : (chartRotation hn E t).val x = (a : ℂ) • x) (i : Half m)
    (hi : traceCoord a = traceCoord (t (chamberOrder hn i))) (k : Half m) (hk : k ≠ i) :
    E.coord x k = 0 := by
  have hne : traceCoord a ≠ traceCoord (t (chamberOrder hn k)) := fun he =>
    hk ((chamberOrder hn).injective (traceCoord_injective ht (he.symm.trans hi)))
  have h := E.rotate_apply (t ∘ chamberOrder hn) x
  rw [chartRotation] at hx
  rw [hx,map_smul] at h
  have he : (a : ℂ) • E.coord x k = pairScale (t (chamberOrder hn k)) (E.coord x k) := congrFun h k
  apply Prod.ext
  · by_contra h1
    have he1 : a = t (chamberOrder hn k) := Units.ext
      (mul_right_cancel₀ h1 (congrArg Prod.fst he))
    exact hne (congrArg traceCoord he1)
  · by_contra h2
    have he2 : a = (t (chamberOrder hn k))⁻¹ := Units.ext
      (mul_right_cancel₀ h2 (congrArg Prod.snd he))
    exact hne ((congrArg traceCoord he2).trans (traceCoord_inv _))

/-- Any real conjugator preserves the signs of the matched planes. -/
theorem planeSigns_eq_of_real (ht : denominator t ≠ 0) (hp : t = act p u)
    (hg : g * chartRotation hn E t = chartRotation hn B u * g) (hr : ExtendsReal g n) :
    planeSigns hn p z' = z := by
  have hu : denominator u ≠ 0 := by
    rw [hp,denominator_act] at ht
    exact (mul_ne_zero_iff.mp ht).2
  funext i
  let x := E.coord.symm (Pi.single i (1,0))
  have hx : E.coord x = Pi.single i (1,0) := E.coord.apply_symm_apply _
  have hnz : x ≠ 0 := by
    intro he
    have h := congrFun hx i
    simp [he] at h
    exact zero_ne_one (α := ℂ) (congrArg Prod.fst h)
  let a := t (chamberOrder hn i)
  have hv : (chartRotation hn E t).val x = (a : ℂ) • x := by
    apply E.coord.injective
    rw [chartRotation,E.rotate_apply,map_smul,hx]
    funext k
    by_cases hk : k = i <;> simp [scale,pairScale,a,hk]
  have hv' : (chartRotation hn B u).val (g.val x) = (a : ℂ) • g.val x := by
    have h : (chartRotation hn B u).val (g.val x) = g.val ((chartRotation hn E t).val x) :=
      congrArg (fun z : full m (complexUnit d) => z.val x) hg.symm
    rw [h,hv,map_smul]
  have he : traceCoord a = traceCoord (u (chamberOrder hn (planeOrder hn p i))) := by
    unfold a
    rw [hp,show chamberOrder hn (planeOrder hn p i) = p.1 (chamberOrder hn i) from
      (chamberOrder hn).apply_symm_apply _]
    simp only [act]
    split <;> simp [traceCoord_inv]
  exact hr.plane_sign E B i (planeOrder hn p i) hnz
    (supported_of_eigen hn E ht hv i rfl) (supported_of_eigen hn B hu hv' _ he)

/-- A coordinate match preserving both the determinant orientation and the real
signature of each plane. -/
def RealPlaneMatch (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (B : ComplexChart f)
    (t u : Coordinates s) (p : Move s) : Prop :=
  t = act p u ∧ planeChange hn E B p ∈ special m (complexUnit d) ∧ planeSigns hn p z' = z

theorem real_conjugate_iff_planeMatch {δ γ : full m d} (ht : denominator t ≠ 0)
    (hδ : ExtendsReal (chartRotation hn E t) δ) (hγ : ExtendsReal (chartRotation hn B u) γ) :
    SOConjugate δ γ ↔ ∃ p : Move s, RealPlaneMatch hn E B t u p := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := E.exists_extension a.val
    have hb' : b * chartRotation hn E t = chartRotation hn B u * b := by
      apply (hb.mul hδ).eq
      rw [ha]
      exact hγ.mul hb
    have hs : SOConjugate (chartRotation hn E t) (chartRotation hn B u) :=
      ⟨⟨b,hb.special_iff.mpr a.property⟩,hb'⟩
    obtain ⟨q,hq,h1⟩ := (soConjugate_iff_planeChange hn E B ht).mp hs
    exact ⟨q,hq,h1,planeSigns_eq_of_real hn E B ht hq hb' hb⟩
  · rintro ⟨q,hq,h1,hs⟩
    obtain ⟨a,ha⟩ := (planeChange_real_iff hn E B q 1).mpr ⟨hs,1,map_one _⟩
    rw [map_one,mul_one] at ha
    refine ⟨⟨a,ha.special_iff.mp h1⟩,?_⟩
    apply (ha.mul hδ).unique
    rw [planeChange_intertwines hn E B q hq]
    exact hγ.mul ha

end ProductGlobalization.Cartan
end Langlands.Endoscopy.Real
