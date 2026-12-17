import Langlands.Endoscopy.Real.RealEllipticAlignmentStatement
import Langlands.Endoscopy.Real.RealEllipticWeylStatement

/-! # Transport of a regular elliptic Lie element by special isometries -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes EllipticFiltration EllipticPosition EllipticAxes
  EllipticToral EllipticDenominator EllipticCohomology EllipticFrame
open _root_.Matrix

namespace EllipticTransport

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m} {e : Chart d s} {f : Chart d t}
    (E : ComplexChart e) (F : ComplexChart f) {k : Fin m → ℝ}

def coordinates : Space m ℂ ≃ₗ[ℂ] Space m ℂ := E.coord.trans (axes m)

/-- The elliptic Lie element with frequencies `k` and a final zero plane. -/
def parameter (k : Fin m → ℝ) : Operators m :=
  (coordinates E).symm.toLinearMap.comp
    ((Matrix.toLin' (Matrix.diagonal (frequency k))).comp (coordinates E).toLinearMap)

theorem parameter_apply (k : Fin m → ℝ) (v : Space m ℂ) :
    coordinates E (parameter E k v) = Matrix.diagonal (frequency k) *ᵥ coordinates E v :=
  (coordinates E).apply_symm_apply _

theorem frame_apply (r : ℂ) (v : Space m ℂ) :
    frame r E *ᵥ coordinates E v = changeBasis m r *ᵥ v := by
  rw [EllipticFrame.apply]
  change changeBasis m r *ᵥ E.coord.symm ((axes m).symm (axes m (E.coord v))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem in_split_basis {T : Mat m} (r : ℂ)
    (h : T * frame r E = frame r E * Matrix.diagonal (frequency k)) (v : Space m ℂ) :
    T *ᵥ (changeBasis m r *ᵥ v) = changeBasis m r *ᵥ parameter E k v := by
  rw [← frame_apply E, ← frame_apply E r (parameter E k v), parameter_apply,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,h]

def inChart (g : full m (complexUnit d)) : Mat m := LinearMap.toMatrix'
  (((coordinates E).symm.trans (g.val.trans (coordinates E))).toLinearMap)

theorem inChart_apply (g : full m (complexUnit d)) (v : Space m ℂ) :
    inChart E g *ᵥ v = coordinates E (g.val ((coordinates E).symm v)) := by
  rw [inChart, LinearMap.toMatrix'_mulVec]; rfl

theorem inChart_det (g : full m (complexUnit d)) :
    (inChart E g).det = (det m (complexUnit d) g).val := by
  rw [inChart, LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
  have he : (coordinates E).symm.trans (g.val.trans (coordinates E)) =
      coordinates E * g.val * (coordinates E)⁻¹ := rfl
  rw [he, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  rfl

theorem axis_pairing (x y : Space m ℂ) :
    ∑ i, coordinates E x i * coordinates E y i.swap = pairing m (complexUnit d) x y := by
  rw [← E.isometry, cross_axes]; rfl

theorem inChart_isometry (g : full m (complexUnit d)) : EllipticFiltration.Isometry (inChart E g) := by
  have hp (v w : Space m ℂ) :
      ∑ i, (inChart E g *ᵥ v) i * (inChart E g *ᵥ w) i.swap = ∑ i, v i * w i.swap := by
    rw [inChart_apply, inChart_apply, axis_pairing]
    change EvenOrthogonal.form m (complexUnit d) (g.val _) (g.val _) = _
    rw [g.property]
    change pairing m (complexUnit d) ((coordinates E).symm v) ((coordinates E).symm w) = _
    rw [← axis_pairing E, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  intro i j
  have h := hp (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.mulVec_single_one] at h
  refine h.trans ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [Pi.single_apply]
  · intro l _ hl
    simp [hl]

theorem rotate (a : Points m) (v : Space m ℂ) :
    coordinates E ((E.rotate a).val v) = Matrix.diagonal (torus a) *ᵥ coordinates E v := by
  change axes m (E.coord _) = _
  rw [E.rotate_apply]
  funext i
  rw [Matrix.mulVec_diagonal]
  cases i <;> rfl

theorem centralizes (ht : RealEllipticToralStatement) (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (g : full m (complexUnit d)) (hg : g ∈ special m (complexUnit d))
    (hc : ∀ x, g.val (parameter E k x) = parameter E k (g.val x)) :
    ∃! a : Points m, g = E.rotate a := by
  have he : inChart E g * Matrix.diagonal (frequency k) = Matrix.diagonal (frequency k) * inChart E g := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (coordinates E).surjective v
    change _ *ᵥ coordinates E x = _ *ᵥ coordinates E x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← parameter_apply, inChart_apply,
      inChart_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hc, parameter_apply]
  have hd : (inChart E g).det = 1 := by rw [inChart_det, show det m _ g = 1 from hg]; rfl
  obtain ⟨a,h⟩ := diagonal_form (inChart_isometry E g) (centralizer ht (inChart_isometry E g) hd he
    (fun _ _ => grade_eq_of_frequency ha hp))
  have hga : g = E.rotate a := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply (coordinates E).injective
    rw [rotate, ← h, inChart_apply, LinearEquiv.symm_apply_apply]
  exact ⟨a,hga,fun b hb => E.rotate_injective (hb.symm.trans hga)⟩

/-- The Weyl translate of the regular Lie element on the target chart. -/
def translate (w : SignedOrder m) (k : Fin m → ℝ) : Operators m :=
  (F.lift w).val.toLinearMap.comp ((parameter F k).comp (F.lift w).val.symm.toLinearMap)

def Moves (k : Fin m → ℝ) (w : SignedOrder m) (g : full m (complexUnit d)) : Prop :=
  ∀ v, g.val (parameter E k v) = translate F w k (g.val v)

theorem transition_parameter (k : Fin m → ℝ) (x : Space m ℂ) :
    (E.transition F).val (parameter E k x) = parameter F k ((E.transition F).val x) := by
  have he (v : Space m ℂ) : coordinates F ((E.transition F).val v) = coordinates E v := by
    change axes m (F.coord _) = _
    rw [E.transition_apply]; rfl
  apply (coordinates F).injective
  rw [he,parameter_apply,parameter_apply,he]

theorem lift_commutes (w : SignedOrder m) :
    E.transition F * E.lift w = F.lift w * E.transition F := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply F.coord.injective
  change F.coord ((E.transition F).val ((E.lift w).val v)) =
    F.coord ((F.lift w).val ((E.transition F).val v))
  rw [E.transition_apply,E.lift_apply,F.lift_apply,E.transition_apply]

theorem canonical (k : Fin m → ℝ) (w : SignedOrder m) :
    Moves E F k w (E.transition F * E.lift w) := by
  rw [lift_commutes]
  intro v
  change (F.lift w).val ((E.transition F).val (parameter E k v)) =
    (F.lift w).val (parameter F k ((F.lift w).val.symm ((F.lift w).val ((E.transition F).val v))))
  rw [transition_parameter, LinearEquiv.symm_apply_apply]

theorem all_moves (ht : RealEllipticToralStatement) (hw : RealEllipticWeylStatement)
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (hEF : E.transition F ∈ special m (complexUnit d))
    (w : SignedOrder m) (g : special m (complexUnit d)) (hg : Moves E F k w g.val) :
    ∃! a : Points m, g.val = E.transition F * (E.lift w * E.rotate a) := by
  let z := E.transition F * E.lift w
  have hz : z ∈ special m (complexUnit d) := (special _ _).mul_mem hEF ((hw m d s e E).1 w)
  have h (x) : (z⁻¹ * g.val).val (parameter E k x) = parameter E k ((z⁻¹ * g.val).val x) := by
    apply z.val.injective
    change z.val (z.val.symm (g.val.val (parameter E k x))) =
      z.val (parameter E k (z.val.symm (g.val.val x)))
    rw [LinearEquiv.apply_symm_apply, hg, show Moves E F k w z from canonical E F k w,
      LinearEquiv.apply_symm_apply]
  obtain ⟨a,ha',hu⟩ := centralizes E ht ha hp (z⁻¹ * g.val)
    ((special _ _).mul_mem ((special _ _).inv_mem hz) g.property) h
  refine ⟨a,?_,fun b hb => hu b ?_⟩
  · dsimp only
    rw [← mul_assoc]; exact inv_mul_eq_iff_eq_mul.mp ha'
  · dsimp only at hb
    rw [← mul_assoc] at hb; exact inv_mul_eq_iff_eq_mul.mpr hb

/-- Correct the orientation using the twisted element itself, which commutes with itself. -/
theorem special_target (hc : RealEllipticComplexificationStatement) {δ : full m d}
    {u : CompactElliptic m} (hu : F.Realizes δ u) :
    ∃ (f' : Chart d t) (F' : ComplexChart f'), E.transition F' ∈ special m (complexUnit d) ∧
      F'.Realizes δ u := by
  rcases det_eq_one_or_neg_one (E.transition F) with hd | hd
  · exact ⟨f,F,Units.ext hd,hu⟩
  let f' := f.conjugate δ
  obtain ⟨F'⟩ := hc m d t f'
  refine ⟨f',F',?_,?_⟩
  · have he := F.transition_det F' rfl
    rw [← Chart.transport_det f f' rfl, Chart.conjugate_transport, F.det_realizes hu] at he
    apply Units.ext
    rw [← E.transition_mul F F', map_mul, Units.val_mul, hd, he]
    simp
  · intro x
    have hr (y : Space m ℝ) : (F.transition F').val (realVector y) = realVector (δ.val y) := by
      rw [F.transition_real F' rfl, Chart.conjugate_transport]
    have h := congrArg (fun g : full m (complexUnit d) => g.val (realVector (δ.val.symm x)))
      (F.transition_twisted F' (includeCircle m u))
    change (F.transition F').val ((F.twisted _).val (realVector (δ.val.symm x))) =
      (F'.twisted _).val ((F.transition F').val (realVector (δ.val.symm x))) at h
    rw [hu, hr, hr, LinearEquiv.apply_symm_apply] at h
    exact h.symm

open EllipticPairing
open EllipticWeil (normalClass)

/-- For a given Weyl translate the class and all numerator evaluations are independent
of the special isometry chosen to transport the Lie element. -/
theorem evaluate (ht : RealEllipticToralStatement) (hw : RealEllipticWeylStatement)
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (hEF : E.transition F ∈ special m (complexUnit d))
    (w : SignedOrder m) (u : CompactElliptic m) {P : Pairing m} (hP : Normalized P) :
    (∃ g : special m (complexUnit d), Moves E F k w g.val) ∧
    ∀ g : special m (complexUnit d), Moves E F k w g.val →
      ∃! p : cycles m, E.Represents F g.val u p ∧
        classOf m p = comparison m (w.pullSigns t / s, fun i => w.pullCircle u (some i)) ∧
        ∀ (r : PairSigns m) (b : Half m → ℕ), b none = 0 →
          P (normalClass m (EllipticCohomology.frequency r b)⁻¹) (classOf m p) =
            (signLabel m (w.pullSigns t / s) r * ellipticCharacter b (w.pullCircle u))⁻¹ := by
  refine ⟨⟨⟨_,(special _ _).mul_mem hEF ((hw m d s e E).1 w)⟩,canonical E F k w⟩,?_⟩
  intro g hg
  obtain ⟨a,he,_⟩ := all_moves E F ht hw ha hp hEF w g hg
  rw [he]
  obtain ⟨p,⟨h,he'⟩,_⟩ := E.class_lift F w (n := E.lift w * E.rotate a) ⟨a,rfl⟩ u
  exact ⟨p,⟨h,he',E.pairing_lift F w ⟨a,rfl⟩ h hP⟩,fun _ hq => E.represents_unique F hq.1 h⟩

end EllipticTransport

end Langlands.Endoscopy.Real
