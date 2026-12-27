import Langlands.Endoscopy.Real.ProductRealRotationSubchamber

/-! # Realizing the two parity quotients on one smaller Cartan -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open TorusCocycle

universe u v w r
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {C : Chamber s k} {a : Move s}

theorem SignBlock.delta_reindex (e : ι ≃o Index s) (t : Coordinates s) :
    SignBlock.delta (t ∘ e) = SignBlock.delta t := by
  apply Fintype.prod_equiv e.toEquiv
  intro i
  apply Fintype.prod_equiv e.toEquiv
  intro j
  simp only [Function.comp_apply,OrderIso.coe_toEquiv,OrderIso.lt_iff_lt]

/-- Correct the orientation by inverting just the distinguished coordinate if necessary. -/
def parityCorrection (hn : s.NO = 2 * (m + 1)) (a : Move s) (d : ℂ) : Move s :=
  let p : Move s := (1,fun _ => false)
  if d = flips a then p else toggle (chamberOrder hn none) p

theorem flips_parityCorrection (hn : s.NO = 2 * (m + 1)) (a : Move s) {d : ℂ}
    (hd : d = 1 ∨ d = -1) : flips (parityCorrection hn a d) * flips a = d := by
  have hi : flips (s := s) (1,fun _ => false) = 1 := by simp [flips]
  unfold parityCorrection
  dsimp only
  split
  · next h => rw [hi,one_mul,h]
  · next h =>
      rw [flips_toggle,hi,neg_one_mul]
      rcases hd with rfl | rfl <;> rcases flips_sign a with ha | ha <;> simp [ha] at h ⊢

theorem Chamber.exists_orientedMove (C : Chamber s k) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) : ∃ a, OrientedSpectrum φ (C.exponent a) := by
  obtain ⟨e,he⟩ := OrientedSpectrum.exists_exponent h hx
  obtain ⟨a,rfl⟩ := (C.signedSpectrum_iff hx e).mp (he.signed h hx)
  exact ⟨a,he⟩

namespace Frame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {F : Frame R 𝔥 P s}
  (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  [PreconnectedSpace (R.cartanSubgroup 𝔥)]

local notation "H" => R.cartanSubgroup 𝔥

/-- Choose a Cartan preimage of a signed permutation of the block coordinates. -/
def blockPoint (e : ι ≃o Index s) (t : ι → Circle) (p : Move s) : H :=
  (F.toTorus_surjective hc ht hind (fun i =>
    if p.2 i then (t (e.symm (p.1 i)))⁻¹ else t (e.symm (p.1 i)))).choose

omit [Fintype ι] [PreconnectedSpace (R.cartanSubgroup 𝔥)] in
theorem values_blockPoint (e : ι ≃o Index s) (t : ι → Circle) (p : Move s) :
    F.values (blockPoint hc ht hind e t p) = act p (coords (t ∘ e.symm)) := by
  have he := (F.toTorus_surjective hc ht hind (fun i =>
    if p.2 i then (t (e.symm (p.1 i)))⁻¹ else t (e.symm (p.1 i)))).choose_spec
  rw [← F.coords_toTorus hc ht,blockPoint,he]
  funext i
  simp only [act,coords,Function.comp_apply]
  split <;> apply Units.ext <;> simp [Units.val_inv_eq_inv_val]

include hP in
theorem regular_blockPoint (he : s.NO % 2 = 0) (e : ι ≃o Index s) (t : ι → Circle)
    (ht' : SignBlock.delta (Circle.toUnits ∘ t) ≠ 0) (p : Move s) :
    R.IsRegular ((blockPoint hc ht hind e t p).val : G) := by
  have he' : coords (s := s) (t ∘ e.symm) ∘ e = Circle.toUnits ∘ t := by ext i; simp [coords]
  rw [← he',SignBlock.delta_reindex,delta_eq_denominator he] at ht'
  rw [F.regular_iff_denominator hc ht hP, values_blockPoint,denominator_act,
    orientation,he,pow_zero,one_mul]
  exact mul_ne_zero (by exact_mod_cast p.1.sign.ne_zero) ht'

include hP h hx in
/-- Every compatible signed permutation gives the same class sum, with the
requested parity imposed on the quotient. -/
theorem ratio_eq_signedClassSum_of_move (ha : OrientedSpectrum φ (C.exponent a))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (e : ι ≃o Index s) {n : ι → ℕ}
    (hk : n = C.weight ∘ e) (t : ι → Circle) (ht' : SignBlock.delta (Circle.toUnits ∘ t) ≠ 0)
    (p : Move s) {d : ℂ} (hp : flips p * flips a = d) :
    SignBlock.ratio n (Circle.toUnits ∘ t) d =
      F.signedClassSum.{u,v,w} hc μ φ (blockPoint hc ht hind e t p) := by
  have he : s.NO % 2 = 0 := by have := h.degree hx; omega
  have he' : coords (s := s) (t ∘ e.symm) ∘ e = Circle.toUnits ∘ t := by ext i; simp [coords]
  have hy := regular_blockPoint hc ht hP hind he e t ht' p
  have hb : flips (moveSubstitution p a) = d := (flips_moveSubstitution p a).trans hp
  rw [← ratio_eq_classSum hc ht hP hind h hx ha he μ _ hy (OrderIso.refl _) rfl rfl rfl]
  change _ = SignBlock.ratio C.weight (F.values (blockPoint hc ht hind e t p)) (flips a)
  rw [values_blockPoint,← he',hk,SignBlock.ratio_reindex,← hb,SignBlock.ratio,SignBlock.ratio,
    delta_eq_denominator he,delta_eq_denominator he,← C.parityAlternant_eq_signBlock,
    ← C.parityAlternant_eq_signBlock]
  simpa only [one_mul] using
    (C.quotient_act he p (flips_moveSubstitution p a) 1 (coords (t ∘ e.symm))).symm

/-- One section suffices for both parities. Choose an oriented exponent and
correct the Cartan point to obtain the requested parity. -/
def blockTrace (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (C : Chamber s k)
    (e : ι ≃o Index s) (t : ι → Circle) (d : ℂ) : ℂ :=
  F.signedClassSum.{u,v,w} hc μ φ (blockPoint hc ht hind e t
    (parityCorrection (h.degree hx) (C.exists_orientedMove h hx).choose d))

include hP in
theorem ratio_eq_blockTrace (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (e : ι ≃o Index s) {n : ι → ℕ} (hk : n = C.weight ∘ e) (t : ι → Circle)
    (ht' : SignBlock.delta (Circle.toUnits ∘ t) ≠ 0) {d : ℂ} (hd : d = 1 ∨ d = -1) :
    SignBlock.ratio n (Circle.toUnits ∘ t) d = blockTrace.{u,v,w,r} hc ht hind h hx μ C e t d :=
  ratio_eq_signedClassSum_of_move hc ht hP hind h hx (C.exists_orientedMove h hx).choose_spec
    μ e hk t ht' _ (flips_parityCorrection (h.degree hx) _ hd)

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
