import Langlands.Stabilization.Local.WeightedReal.PrimeFaceWeight
import Langlands.LinearAlgebra.GMFamiliesFaceTheta
import Langlands.LinearAlgebra.GMFamilyGramCoordinates
import Langlands.LinearAlgebra.GMFamilyGramVolume
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilySmoothDivision
import Langlands.LinearAlgebra.GMFamilySliceCoarse

/-! # Orthogonal restriction of the theta quotient -/

noncomputable section

open Classical Langlands.GMFamily
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a b : Submodule ℝ E} {P Q K : Finset E}

namespace PrimeWeight

private abbrev Active (a : Submodule ℝ E) (P Q : Finset E) :=
  {i : simpleRoots a P // i ∉ faceIndices a P Q}

private def weight (a : Submodule ℝ E) (P Q : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  (gramVolume (fun i : faceIndices a P Q => (i.1 : a)) : ℂ) *
  (gramVolume (fun i : simpleRoots a P => (i : a)) : ℂ)⁻¹ *
  ∏ i : Active a P Q, (Complex.I * (Λ (i.1 : a) : ℂ))

private theorem smooth : ContDiff ℝ ∞ (weight a P Q) := by
  unfold weight
  apply ContDiff.mul contDiff_const
  refine contDiff_prod fun i _ => ?_
  exact contDiff_imaginaryFactor (V := StrongDual ℝ a) (ContinuousLinearMap.apply ℝ ℝ (i.1 : a))

private theorem vanishes (i : simpleRoots a P) (hi : i ∉ faceIndices a P Q)
    (Λ : StrongDual ℝ a) (hΛ : Λ i = 0) : weight a P Q Λ = 0 := by
  unfold weight
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Active a P Q)) (by simp [hΛ])

private def split (J : Finset (simpleRoots a P)) :
    (J ⊕ {i : simpleRoots a P // i ∉ J}) ≃ simpleRoots a P :=
  Equiv.sumCompl (· ∈ J)

private theorem factor (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ faces R a) (h : Q ⊆ P) (Λ : StrongDual ℝ a) :
    theta a P Λ = theta a (P ∩ leviRoots R Q) Λ * weight a P Q Λ := by
  let J := faceIndices a P Q
  have hi : LinearIndependent ℝ (fun i : J => (i.1 : a)) :=
    (simpleRoots_independent hR ha hP).comp _ Subtype.val_injective
  have hn := Complex.ofReal_ne_zero.mpr ((gramVolume_pos_iff _).mpr hi).ne'
  have he := (split J).prod_comp (fun i : simpleRoots a P => Complex.I * (Λ i : ℂ))
  rw [Fintype.prod_sum_type] at he
  rw [theta_inter_leviRoots hR hP hQ h, theta, thetaOf, thetaOf, ← he]
  let x := (gramVolume (fun i : simpleRoots a P => (i : a)) : ℂ)⁻¹
  let y := (gramVolume (fun i : J => (i.1 : a)) : ℂ)
  let s := ∏ i : J, Complex.I * (Λ (i.1 : a) : ℂ)
  let t := ∏ i : Active a P Q, Complex.I * (Λ (i.1 : a) : ℂ)
  change x * (s * t) = y⁻¹ * s * (y * x * t)
  have hy : y ≠ 0 := hn
  field_simp

private theorem diagonal (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hP' : P ∈ faces R a) : weight a P P = theta a P := by
  funext Λ
  have he := factor hR ha hP hP' (Finset.Subset.refl P) Λ
  rw [theta_inter_leviRoots hR hP hP' (Finset.Subset.refl P)] at he
  let _ : IsEmpty ↥(faceIndices a P P) := ⟨fun i => by simpa using i.property⟩
  rwa [thetaOf_isEmpty, one_mul, eq_comm] at he

private theorem project_sub (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ faces R a) (h : Q ⊆ P) (v : a) :
    (v : E) - (chamberSpan (faceIndices a P Q)).starProjection (v : E) =
      (restrictedRoot (faceSpace R a Q) (v : E) : E) := by
  let U := chamberSpan (faceIndices a P Q)
  have h₁ : (v : E) - U.starProjection v ∈ faceSpace R a Q := by
    rw [faceSpace_eq_chamberSpan_orthogonal hR hP hQ h]
    exact ⟨a.sub_mem v.prop (chamberSpan_le _ (U.starProjection_apply_mem _)),
      U.sub_starProjection_mem_orthogonal _⟩
  change _ = (faceSpace R a Q).starProjection (v : E)
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal h₁
  rw [sub_sub_cancel, faceSpace_eq_chamberSpan_orthogonal hR hP hQ h]
  exact Submodule.orthogonal_le inf_le_right
    (U.le_orthogonal_orthogonal (U.starProjection_apply_mem _))

private theorem volumes (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ faces R a) (h : Q ⊆ P) :
    gramVolume (fun i : simpleRoots a P => (i : a)) =
      gramVolume (fun i : faceIndices a P Q => (i.1 : a)) *
      gramVolume (fun i : Active a P Q => restrictedRoot (faceSpace R a Q) ((i.1 : a) : E)) := by
  let J := faceIndices a P Q
  let u (i : J) : E := (i.1 : a)
  let w (i : Active a P Q) : E := (i.1 : a)
  have hi : LinearIndependent ℝ u := ((simpleRoots_independent hR ha hP).comp _
    Subtype.val_injective).map' a.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hv := gramVolume_sumElim_sub_starProjection (chamberSpan J) u
    (fun i => Submodule.subset_span (Set.mem_range_self i)) hi
    (by rw [chamberSpan, finrank_span_eq_card hi]) w
  have he : (fun i : simpleRoots a P => ((i : a) : E)) ∘ split J = Sum.elim u w := by
    funext i
    cases i <;> rfl
  have hr := gramVolume_reindex (split J) (fun i : simpleRoots a P => ((i : a) : E))
  rw [he, hv] at hr
  have hs : (fun i => w i - (chamberSpan J).starProjection (w i)) =
      fun i : Active a P Q => (restrictedRoot (faceSpace R a Q) ((i.1 : a) : E) : E) :=
    funext fun i => project_sub hR hP hQ h (i.1 : a)
  rw [hs] at hr
  exact hr.symm

private theorem projected_basis (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hQ : Q ∈ faces R a) (h : Q ⊆ P) :
    ∃ e : Active a P Q ≃ simpleRoots (faceSpace R a Q) Q,
      ∀ i, (e i : faceSpace R a Q) = restrictedRoot (faceSpace R a Q) ((i.1 : a) : E) := by
  let b := faceSpace R a Q
  let f (i : Active a P Q) := restrictedRoot b ((i.1 : a) : E)
  have hf : LinearIndependent ℝ f := by
    apply (gramVolume_pos_iff _).mp
    have hp := (gramVolume_pos_iff _).mpr (simpleRoots_independent hR ha hP)
    rw [volumes hR ha hP hQ h] at hp
    have hj := (gramVolume_pos_iff _).mpr
      ((simpleRoots_independent hR ha hP).comp (fun i : faceIndices a P Q => i.val)
        Subtype.val_injective)
    exact pos_of_mul_pos_right hp hj.le
  suffices he : ∀ y : b, y ∈ simpleRoots b Q ↔ ∃ i, f i = y by
    let g (i : Active a P Q) : simpleRoots b Q := ⟨f i, (he _).mpr ⟨i, rfl⟩⟩
    have hg : Function.Bijective g := by
      refine ⟨fun i j hij => hf.injective (congrArg Subtype.val hij), fun y => ?_⟩
      obtain ⟨i, hi⟩ := (he y).mp y.prop
      exact ⟨i, Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective g hg, fun _ => rfl⟩
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hP
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  obtain ⟨x, hx, hpx⟩ := exists_regular_ambient_chamber hR p
  have hqx : q ∈ chamberClosure R x := by
    intro r hr
    have hrR := (mem_posSet_iff.mp hr).1
    by_cases hr' : restrictedRoot a r = 0
    · exact (pairing_zero_of_projection_zero hr' hq).ge
    exact closure_of_positive_subset hR hP h r (mem_posSet_iff.mpr
      ⟨hrR, lt_of_le_of_ne (hpx r hr) (hp.2 r hrR hr').symm⟩)
  have hb : b = leviSpaceOf R q := faceSpace_posSet_eq hR ha hq
  have h₁ := simpleRoots_posSet_eq_image hR hx hpx (leviSpaceOf_eq_of_isRegular ha hp).symm
  have h₂ := simpleRoots_posSet_eq_image hR hx hqx hb
  have hn (i : simpleRoots a (posSet R p)) {r : E} (he : restrictedRoot a r = (i : a)) :
      i ∉ faceIndices a (posSet R p) (posSet R q) ↔ ⟪r, q⟫ ≠ 0 := by
    rw [mem_faceIndices_posSet hR hP (⟨q, hq⟩ : a) h, ← he, inner_restrictedRoot_subtype]
  intro y
  rw [h₂, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨hr, hrq⟩ := Finset.mem_filter.mp hr
    have hrp : ⟪r, p⟫ ≠ 0 := by
      intro hz
      have hrR := (mem_posSet_iff.mp (Finset.mem_filter.mp hr).1).1
      exact hrq (pairing_zero_of_projection_zero (restrictedRoot_eq_zero_of_pairing_eq_zero
        (leviSpaceOf_eq_of_isRegular ha hp).symm hrR hz) hq)
    let i : simpleRoots a (posSet R p) := ⟨restrictedRoot a r, by
      rw [h₁]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrp⟩, rfl⟩⟩
    exact ⟨⟨i, (hn i (r := r) rfl).mpr hrq⟩, restrictedRoot_nested (faceSpace_le _) r⟩
  · rintro ⟨i, rfl⟩
    have hm := (congrArg (fun s : Finset a => (i.val : a) ∈ s) h₁).mp i.val.prop
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hm
    refine ⟨r, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (hn i.val he).mp i.prop⟩, ?_⟩
    change restrictedRoot b r = restrictedRoot b ((i.1 : a) : E)
    rw [← he, restrictedRoot_nested (show b ≤ a from faceSpace_le _)]

private theorem eval_face (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ faces R a) (h : Q ⊆ P) (Λ : StrongDual ℝ a) :
    weight a P Q (paramProj a (faceSpace R a Q) Λ) =
      theta (faceSpace R a Q) Q (restrictParam a (faceSpace R a Q) Λ) := by
  let b := faceSpace R a Q
  let f (i : Active a P Q) : b := restrictedRoot b ((i.1 : a) : E)
  obtain ⟨e, he⟩ := projected_basis hR ha hP hQ h
  have ht : theta b Q (restrictParam a b Λ) = thetaOf b f (restrictParam a b Λ) := by
    unfold theta
    rw [← thetaOf_reindex b e]
    have he' : (fun i => (e i : b)) = f := funext he
    rw [he']
  rw [ht]
  let x := (gramVolume (fun i : faceIndices a P Q => (i.1 : a)) : ℂ)
  let y := (gramVolume f : ℂ)
  let t := ∏ i : Active a P Q, Complex.I * (restrictParam a b Λ (f i) : ℂ)
  have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr ((gramVolume_pos_iff _).mpr
    ((simpleRoots_independent hR ha hP).comp (fun i : faceIndices a P Q => i.val)
      Subtype.val_injective)).ne'
  unfold weight
  rw [volumes hR ha hP hQ h, Complex.ofReal_mul]
  change x * (x * y)⁻¹ * t = y⁻¹ * t
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

omit [FiniteDimensional ℝ E] in
private theorem levi_face (hQ : Q ∈ faces R a) {T : Finset E} (ht : T ⊆ R) :
    Q ∩ T ∈ faces T a := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  refine mem_faces_iff.mpr ⟨q, hq, ?_⟩
  ext r
  simp only [Finset.mem_inter, mem_posSet]
  exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh => ⟨⟨ht hh.1, hh.2⟩, hh.1⟩⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem levi_le (h : K ⊆ Q) : leviRoots R Q ⊆ leviRoots R K := by
  intro r hr
  obtain ⟨hr, h₁, h₂⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hr, fun hk => h₁ (h hk), fun hk => h₂ (h hk)⟩

omit [FiniteDimensional ℝ E] in
private theorem levi_inter (hR : IsRootSet R) (hK : K ∈ faces R a) (h : K ⊆ Q) :
    leviRoots (leviRoots R K) (Q ∩ leviRoots R K) = leviRoots R Q := by
  ext r
  constructor
  · intro hr
    obtain ⟨hr, h₁, h₂⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,
      fun hq => h₁ (Finset.mem_inter.mpr ⟨hq, hr⟩),
      fun hq => h₂ (Finset.mem_inter.mpr ⟨hq, neg_mem_rootSet (isRootSet_leviRoots hR hK) hr⟩)⟩
  · intro hr
    have hh := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨levi_le h hr, fun he => hh.1 (Finset.mem_inter.mp he).1,
      fun he => hh.2 (Finset.mem_inter.mp he).1⟩

private theorem dense_theta (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) : Dense {Λ | theta a P Λ ≠ 0} := by
  let l : simpleRoots a P → StrongDual ℝ a →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.apply ℝ ℝ (i : a)
  have hi := simpleRoots_independent hR ha hP
  have hl : ∀ i ∈ Finset.univ, l i ≠ 0 := by
    intro i _ he
    exact (real_inner_self_pos.mpr (hi.ne_zero i)).ne'
      (DFunLike.congr_fun he (innerSL ℝ (i : a)))
  refine (dense_nonzero_forms (V := StrongDual ℝ a) Finset.univ l hl).mono fun Λ hΛ => ?_
  have hv := Complex.ofReal_ne_zero.mpr ((gramVolume_pos_iff _).mpr hi).ne'
  exact mul_ne_zero (inv_ne_zero hv) (Finset.prod_ne_zero_iff.mpr fun i hi' =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hΛ i hi')))

private theorem restrict_weight (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hK : K ∈ faces R a) (hKP : K ⊆ P)
    (hQ : Q ∈ faces R a) (hKQ : K ⊆ Q) (hQP : Q ⊆ P) (Λ : StrongDual ℝ a) :
    let b := faceSpace R a Q
    let μ := restrictParam a b Λ
    theta b Q μ = theta b (Q ∩ leviRoots R K) μ * weight a P K (paramProj a b Λ) := by
  let T := leviRoots R K
  have ht := isRootSet_leviRoots hR hK
  have hat := isLeviSpace_leviRoots_of_mem_faces hR ha hK
  have hp : P ∩ T ∈ parabolics T a := inter_leviRoots_mem_parabolics hP
  have hq : Q ∩ T ∈ faces T a := levi_face hQ (Finset.filter_subset ..)
  have h : Q ∩ T ⊆ P ∩ T := Finset.inter_subset_inter hQP (Finset.Subset.refl T)
  have he : leviRoots T (Q ∩ T) = leviRoots R Q := levi_inter hR hK hKQ
  have hf : faceSpace T a (Q ∩ T) = faceSpace R a Q := by unfold faceSpace; rw [he]
  have hi : P ∩ T ∩ leviRoots R Q = P ∩ leviRoots R Q := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (levi_le hKQ)]
  have hw : weight a P Q =
      fun μ => weight a (P ∩ T) (Q ∩ T) μ * weight a P K μ := by
    refine Continuous.ext_on (dense_theta (isRootSet_leviRoots hR hQ)
      (isLeviSpace_leviRoots_of_mem_faces hR ha hQ) (inter_leviRoots_mem_parabolics hP))
      smooth.continuous (smooth.continuous.mul smooth.continuous) ?_
    intro μ hμ
    have hc := factor ht hat hp hq h μ
    rw [he, hi] at hc
    apply mul_left_cancel₀ (show theta a (P ∩ leviRoots R Q) μ ≠ 0 from hμ)
    rw [← factor hR ha hP hQ hQP, factor hR ha hP hK hKP, ← mul_assoc, ← hc]
  have hs := eval_face ht hat hp hq h Λ
  rw [hf] at hs
  dsimp only
  rw [← eval_face hR ha hP hQ hQP, hw]
  exact congrArg (· * weight a P K (paramProj a (faceSpace R a Q) Λ)) hs

end PrimeWeight

open PrimeWeight in
theorem primeFaceWeight (R : Finset E) (a : Submodule ℝ E) : PrimeFaceWeightStatement R a := by
  intro hR ha P hP K hK hKP
  refine ⟨weight a P K, smooth, ?_, factor hR ha hP hK hKP, vanishes,
    fun _ hQ hKQ hQP => restrict_weight hR ha hP hK hKP hQ hKQ hQP⟩
  rintro rfl
  exact diagonal hR ha hP hK

end Langlands.Stabilization.Local.WeightedReal
