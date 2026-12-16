import Langlands.Endoscopy.Real.CompactBinaryCentralizerStatement

/-! # The two signs in the full centralizer of a nonsplit binary section -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil SemidirectProduct

namespace CompactBinary

/-- A torus point fixed by inversion acts by a scalar even before changing basis. -/
private theorem scalar_apply (g : dual 0) (t : ℂˣ) (ht : t⁻¹ = t)
    (hg : sourceMatrix (1 : ℂ) g.val = binaryDiagonal t) (v : Space 0 ℂ) :
    g.val.val v = t.val • v := by
  have hc := (sourceStatement ℂ 0 1 ℂ 1 (by simp)).1
  let C := changeBasis 0 (1 : ℂ)
  have hint : sourceMatrix (1 : ℂ) g.val * C = C * matrix g.val :=
    Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hc)
  have hd : binaryDiagonal t = t.val • (1 : Matrix (Index 0) (Index 0) ℂ) := by
    rw [binaryDiagonal, ht, Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    cases i <;> rfl
  have he : g.val.val.toLinearMap = t.val • LinearMap.id := by
    apply LinearMap.toMatrix'.injective
    rw [map_smul, LinearMap.toMatrix'_id]
    rw [← hc.mul_right_inj]
    rw [hg, hd, Matrix.smul_mul, one_mul] at hint
    rw [Matrix.mul_smul, mul_one]
    exact hint.symm
  exact DFunLike.congr_fun he v

/-- The two-torsion in the dual torus is the group of scalar signs. -/
private theorem scalar_signs :
    ∃ f : ℤˣ →* dual 0, Function.Injective f ∧
      (∀ x : dual 0, x⁻¹ = x ↔ ∃ a, f a = x) ∧
      ∀ (a : ℤˣ) (v : Space 0 ℂ), (f a).val.val v = ((a : ℤ) : ℂ) • v := by
  obtain ⟨u, hu⟩ := binary ℂ 1 1 (by simp)
  let i := Units.map (Int.castRingHom ℂ).toMonoidHom
  have hi (a : ℤˣ) : (i a)⁻¹ = i a := by
    rw [← map_inv]
    rcases Int.units_eq_one_or a with rfl | rfl <;> simp
  refine ⟨u.toMonoidHom.comp i, ?_, ?_, fun a v => scalar_apply _ _ (hi a) (hu (i a)).1 v⟩
  · intro a b hab
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    exact congrArg Units.val (u.injective hab)
  · intro x
    constructor
    · obtain ⟨t, rfl⟩ := u.surjective x
      intro hx
      rw [← map_inv, u.injective.eq_iff] at hx
      have ht : t.val ^ 2 = 1 := by
        rw [sq]
        nth_rw 2 [← hx]
        exact t.val_inv
      rcases sq_eq_one_iff.mp ht with h | h
      · refine ⟨1, congrArg u (Units.ext ?_)⟩
        simpa [i] using h.symm
      · refine ⟨-1, congrArg u (Units.ext ?_)⟩
        simpa [i] using h.symm
    · rintro ⟨a, rfl⟩
      change (u (i a))⁻¹ = u (i a)
      rw [← map_inv, hi]

private theorem action_fixed {x : dual 0} (hx : x⁻¹ = x) (b : ℤˣ) :
    dualAction 0 b x = x := by
  rcases Int.units_eq_one_or b with rfl | rfl
  · rw [map_one, MulAut.one_apply]
  · rw [inversion, hx]

/-- In coordinates normalizing the section, commutation is exactly the fixed
point condition on the first coordinate. It suffices to test at `j`. -/
private theorem centralizes_iff_fixed {χ : RealWeil →* ℤˣ} (hj : χ j = -1)
    (φ : OrthogonalSection 0 χ)
    (K : full 0 (1 : ℂˣ) ≃* (dual 0 ⋊[dualAction 0] ℤˣ))
    (hK : ∀ w, K (φ.toFull w) = inr (χ w)) (g : full 0 (1 : ℂˣ)) :
    g ∈ fullParameterCentralizer φ.toFull ↔ (K g).left⁻¹ = (K g).left := by
  have test (w : RealWeil) : φ.toFull w * g = g * φ.toFull w ↔
      dualAction 0 (χ w) (K g).left = (K g).left := by
    rw [← K.injective.eq_iff, map_mul, map_mul, hK]
    constructor
    · intro e
      simpa using congrArg SemidirectProduct.left e
    · intro e
      exact SemidirectProduct.ext (by simpa using e) (mul_comm (χ w) (K g).right)
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  constructor
  · intro hg
    have he := (test j).mp (hg j)
    rwa [hj, inversion] at he
  · exact fun hx w => (test w).mpr (action_fixed hx _)

/-- Lift the two signs through the chosen coordinates. The component action
on the scalar signs is trivial, so the product law is coordinatewise. -/
private theorem lift_signs {χ : RealWeil →* ℤˣ} (hj : χ j = -1)
    (φ : OrthogonalSection 0 χ)
    (K : full 0 (1 : ℂˣ) ≃* (dual 0 ⋊[dualAction 0] ℤˣ))
    (hK : ∀ w, K (φ.toFull w) = inr (χ w))
    (f : ℤˣ →* dual 0) (hf : Function.Injective f)
    (hr : ∀ x : dual 0, x⁻¹ = x ↔ ∃ a, f a = x) :
    ∃ e : ℤˣ × ℤˣ ≃* fullParameterCentralizer φ.toFull,
      ∀ s, K (e s).val = ⟨f s.1, s.2⟩ := by
  have fixed (a : ℤˣ) : (f a)⁻¹ = f a := (hr _).mpr ⟨a, rfl⟩
  let E (s : ℤˣ × ℤˣ) : fullParameterCentralizer φ.toFull :=
    ⟨K.symm ⟨f s.1, s.2⟩, by
      rw [centralizes_iff_fixed hj φ K hK, K.apply_symm_apply]
      exact fixed s.1⟩
  have hE (s) : K (E s).val = ⟨f s.1, s.2⟩ := K.apply_symm_apply _
  have hmul (s t) : E (s * t) = E s * E t := by
    apply Subtype.ext
    apply K.injective
    rw [Subgroup.coe_mul, map_mul, hE, hE, hE]
    refine SemidirectProduct.ext ?_ rfl
    change f (s.1 * t.1) = f s.1 * dualAction 0 s.2 (f t.1)
    rw [map_mul, action_fixed (fixed t.1)]
  have hb : Function.Bijective E := by
    constructor
    · intro s t h
      have e := (hE s).symm.trans ((congrArg (fun x => K x.val) h).trans (hE t))
      exact Prod.ext (hf (congrArg SemidirectProduct.left e)) (congrArg SemidirectProduct.right e)
    · intro g
      obtain ⟨a, ha⟩ := (hr _).mp ((centralizes_iff_fixed hj φ K hK _).mp g.property)
      refine ⟨(a, (K g.val).right), Subtype.ext (K.injective ?_)⟩
      rw [hE]
      exact SemidirectProduct.ext ha rfl
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' E hmul) hb, hE⟩

end CompactBinary

open CompactBinary

/-- For each normalization the two signs act by scalar multiplication and
reflection, with the second sign recording the component. -/
theorem compactBinaryCentralizer : CompactBinaryCentralizerStatement := by
  intro χ hj φ h hh
  let A := MulEquiv.ofBijective _ (assemble_bijective 0 (1 : ℂˣ))
  let K := (MulAut.conj h.val).trans A.symm
  have hK (w) : K (φ.toFull w) = inr (χ w) := by
    apply A.injective
    unfold K
    rw [MulEquiv.trans_apply, A.apply_symm_apply, MulAut.conj_apply,
      canonical φ h hh, mul_inv_cancel_right]
    change _ = 1 * component 0 (1 : ℂˣ) (χ w)
    rw [one_mul]
  obtain ⟨f, hf, hr, hv⟩ := scalar_signs
  obtain ⟨e, he⟩ := lift_signs hj φ K hK f hf hr
  refine ⟨e, fun s => ⟨?_, fun v => ?_⟩⟩
  · have hp := congrArg SemidirectProduct.right (he s)
    change (A.symm (h.val * (e s).val * h.val⁻¹)).right = s.2 at hp
    rw [map_mul, map_mul, map_inv, mul_right, mul_right, inv_right,
      mul_comm (A.symm h.val).right, mul_inv_cancel_right] at hp
    exact hp
  · have hn := congrArg A (he s)
    change A (A.symm (h.val * (e s).val * h.val⁻¹)) = (f s.1).val * component 0 (1 : ℂˣ) s.2 at hn
    rw [A.apply_symm_apply, mul_inv_eq_iff_eq_mul] at hn
    exact (congrArg (fun g : full 0 (1 : ℂˣ) => g.val v) hn).trans (hv s.1 _)

end Langlands.Endoscopy.Real
