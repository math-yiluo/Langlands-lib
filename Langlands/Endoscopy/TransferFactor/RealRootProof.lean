import Langlands.Endoscopy.TransferFactor.RealRoot

/-! # Comparison of real elliptic root products -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
namespace Langlands.Endoscopy.TransferFactor
namespace RealRoot
open Langlands.Endoscopy.Real.EllipticDiscriminant

section Orbits
variable {X : Type} [AddCommGroup X] {ρ : Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) X}
  {R S : Finset X} {a : X → ℂˣ} {χ : X → ℂˣ → ℂˣ} {γ : Multiplicative X →* ℂˣ}

omit [AddCommGroup X] in
lemma mem_positive {α : X} : α ∈ positive S a ↔ α ∈ S ∧ (a α : ℂ) = Complex.I := by
  classical
  simp only [positive, Finset.mem_filter]

lemma denominator_ne (hreg : ∀ α ∈ R, rootValue γ α ≠ 1) (hsub : S ⊆ R) :
    denominator (values S a γ) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro α _
  exact sub_ne_zero.mpr (hreg _ (hsub (mem_positive.mp α.property).1)).symm

lemma fixed_I (σ : ℂ ≃ₐ[ℝ] ℂ) (h : σ Complex.I = Complex.I) : σ = 1 := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with he | he
  · exact AlgEquiv.ext fun z => DFunLike.congr_fun he z
  · have hi : σ Complex.I = -Complex.I := (DFunLike.congr_fun he Complex.I).trans Complex.conj_I
    have := congrArg Complex.im (hi.symm.trans h)
    norm_num at this

lemma orbit_product (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ) (hγ : IsRationalPoint ρ γ)
    (hc : IsEllipticChoice ρ R a χ) (hreg : ∀ α ∈ R, rootValue γ α ≠ 1)
    (hsub : S ⊆ R) (hneg : ∀ α ∈ S, -α ∈ S) :
    Real.EllipticDiscriminant.deltaII (values S a γ) =
      ∏ O ∈ orbits ρ S, chiValue (χ O.out) (rootArgument a γ O.out) := by
  classical
  unfold Real.EllipticDiscriminant.deltaII
  refine Finset.prod_bij (fun α _ => Quotient.mk (orbitSetoid ρ) α.val) ?_ ?_ ?_ ?_
  · intro α _
    exact Finset.mem_image.mpr ⟨α.val, (mem_positive.mp α.property).1, rfl⟩
  · intro α _ β _ he
    obtain ⟨σ, hσ⟩ : ∃ σ, ρ σ β.val = α.val := Quotient.exact he
    obtain ⟨hb, hi⟩ := mem_positive.mp β.property
    have hs := ha.galois σ β.val (hsub hb)
    rw [hσ, (mem_positive.mp α.property).2, hi] at hs
    rw [fixed_I σ hs.symm, map_one] at hσ
    exact Subtype.ext hσ.symm
  · intro O hO
    obtain ⟨β, hb, he⟩ := Finset.mem_image.mp hO
    rcases hc.signs β (hsub hb) with hp | hn
    · exact ⟨⟨β, mem_positive.mpr ⟨hb, hp⟩⟩, Finset.mem_univ _, he⟩
    · have hm : -β ∈ positive S a := mem_positive.mpr
        ⟨hneg β hb, by rw [ha.neg β (hsub hb), hn, neg_neg]⟩
      refine ⟨⟨-β, hm⟩, Finset.mem_univ _, Eq.trans ?_ he⟩
      exact Quotient.sound ⟨Complex.conjAe, hc.imaginary β (hsub hb)⟩
  · intro α _
    obtain ⟨hb, hi⟩ := mem_positive.mp α.property
    let O := Quotient.mk (orbitSetoid ρ) α.val
    obtain ⟨σ, hσ⟩ : ∃ σ, ρ σ α.val = O.out := Quotient.exact O.out_eq
    have hn : rootArgument a γ α.val ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (hreg _ (hsub hb))) (a α.val).ne_zero
    change (phase ((rootValue γ α.val - 1) / Complex.I))⁻¹ =
      chiValue (χ O.out) (rootArgument a γ O.out)
    rw [← hσ, chiValue_rootArgument_galois ha hχ hγ σ (hsub hb), chiValue,
      dite_eq_right hn, hc.inversePhase _ (hsub hb) hi, Units.val_mk0, rootArgument, hi]

lemma deltaII_ne {ι : Type} [Fintype ι] {z : ι → ℂ} (hz : denominator z ≠ 0) :
    Real.EllipticDiscriminant.deltaII z ≠ 0 := by
  rw [deltaII_eq]
  exact inv_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hz)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

lemma deltaII_ratio (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hγ : IsRationalPoint ρ γ) (hc : IsEllipticChoice ρ R a χ)
    (hreg : ∀ α ∈ R, rootValue γ α ≠ 1) (hR : IsGaloisRootSet ρ R)
    (hsub : S ⊆ R) (hneg : ∀ α ∈ S, -α ∈ S) :
    TransferFactor.deltaII ρ R S a χ γ = Real.EllipticDiscriminant.deltaII (values R a γ) /
      Real.EllipticDiscriminant.deltaII (values S a γ) := by
  classical
  have hdiff : ∀ α ∈ R \ S, -α ∈ R \ S := by
    intro α hα
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hα
    exact Finset.mem_sdiff.mpr ⟨hR.neg_mem _ h, fun he => hn (neg_neg α ▸ hneg _ he)⟩
  unfold TransferFactor.deltaII
  rw [← orbit_product ha hχ hγ hc hreg Finset.sdiff_subset hdiff]
  apply (eq_div_iff (deltaII_ne (denominator_ne hreg hsub))).mpr
  have heq : positive (R \ S) a = positive R a \ positive S a := by
    ext α
    simp only [mem_positive, Finset.mem_sdiff]
    tauto
  have hs : positive S a ⊆ positive R a := Finset.filter_subset_filter _ hsub
  let g := fun α => (phase ((rootValue γ α - 1) / Complex.I))⁻¹
  unfold Real.EllipticDiscriminant.deltaII values
  rw [Finset.prod_coe_sort (f := g), Finset.prod_coe_sort (f := g),
    Finset.prod_coe_sort (f := g), heq, Finset.prod_sdiff hs]

lemma product_paired (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ γ)
    (hc : IsEllipticChoice ρ R a χ) (hsub : S ⊆ R) (hneg : ∀ α ∈ S, -α ∈ S) :
    (∏ α ∈ S, (rootValue γ α - 1)) = pairedProduct (values S a γ) := by
  classical
  let p := fun α => (a α : ℂ) = Complex.I
  have hminus : (∏ α ∈ S with ¬ p α, (rootValue γ α - 1)) =
      ∏ α ∈ positive S a, (star (rootValue γ α) - 1) := by
    symm
    refine Finset.prod_bij (fun α _ => -α) ?_ (fun _ _ _ _ he => neg_injective he) ?_ ?_
    · intro α hα
      obtain ⟨hm, hi⟩ := mem_positive.mp hα
      refine Finset.mem_filter.mpr ⟨hneg _ hm, ?_⟩
      unfold p
      rw [ha.neg _ (hsub hm), hi]
      intro he
      have := congrArg Complex.im he
      norm_num at this
    · intro β hβ
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hβ
      refine ⟨-β, mem_positive.mpr ⟨hneg _ hm, ?_⟩, neg_neg _⟩
      rw [ha.neg _ (hsub hm), (hc.signs β (hsub hm)).resolve_left hn, neg_neg]
    · intro α hα
      rw [← hc.imaginary _ (hsub (mem_positive.mp hα).1), rootValue, rootValue,
        hγ Complex.conjAe α]
      rfl
  rw [← Finset.prod_filter_mul_prod_filter_not S p, hminus]
  change (∏ α ∈ positive S a, (rootValue γ α - 1)) * _ = _
  unfold pairedProduct denominator values
  rw [Finset.prod_coe_sort (f := fun α => 1 - rootValue γ α), star_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [star_sub, star_one]
  ring

lemma descend_image (r : ℝ) : descend (F := ℝ) (r : ℂ) = r := by
  have h : ∃ y : ℝ, algebraMap ℝ ℂ y = (r : ℂ) := ⟨r, rfl⟩
  rw [descend, dite_eq_left h]
  exact Complex.ofReal_injective h.choose_spec

lemma weyl_eq (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ γ)
    (hc : IsEllipticChoice ρ R a χ) (hsub : S ⊆ R) (hneg : ∀ α ∈ S, -α ∈ S) :
    weylDiscriminant (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) S γ =
      ‖denominator (values S a γ)‖ := by
  rw [weylDiscriminant, product_paired ha hγ hc hsub hneg, pairedProduct, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, descend_image]
  change _root_.Real.sqrt |‖denominator (values S a γ)‖ ^ 2| = _
  rw [abs_of_nonneg (sq_nonneg _), _root_.Real.sqrt_sq (norm_nonneg _)]

end Orbits

lemma phase_identity {ι κ : Type} [Fintype ι] [Fintype κ] {dG dH qG qH : ℕ}
    (hG : 2 * qG = dG + Fintype.card ι) (hH : 2 * qH = dH + Fintype.card κ) :
    (Complex.I ^ dH / Complex.I ^ dG) * (Complex.I ^ Fintype.card κ / Complex.I ^ Fintype.card ι) =
      (-1 : ℂ) ^ qG / (-1 : ℂ) ^ qH := by
  rw [div_mul_div_comm, ← pow_add, ← pow_add, ← hH, ← hG, pow_mul, pow_mul, Complex.I_sq]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, inv_neg, inv_one, mul_comm]

lemma agrees_of_ratios {ι κ : Type} [Fintype ι] [Fintype κ] (zG : ι → ℂ) (zH : κ → ℂ)
    (hG : denominator zG ≠ 0) (hH : denominator zH ≠ 0) :
    Agrees zG zH (Real.EllipticDiscriminant.deltaII zG / Real.EllipticDiscriminant.deltaII zH)
      (‖denominator zG‖ / ‖denominator zH‖) := by
  have hv : ((‖denominator zG‖ / ‖denominator zH‖ : ℝ) : ℂ) =
      Real.EllipticDiscriminant.deltaIV (pairedProduct zG) /
      Real.EllipticDiscriminant.deltaIV (pairedProduct zH) := by
    rw [Complex.ofReal_div, pairedProduct, pairedProduct, deltaIV_mul_star, deltaIV_mul_star]
  refine ⟨rfl, hv, div_ne_zero (deltaII_ne hG) (deltaII_ne hH),
    div_pos (norm_pos_iff.mpr hG) (norm_pos_iff.mpr hH), ?_⟩
  intro dG dH qG qH eqG eqH
  rw [hv, div_div_div_comm, ← inv_div (Real.EllipticDiscriminant.deltaIV (pairedProduct zG)),
    ← inv_div (Real.EllipticDiscriminant.deltaIV (pairedProduct zH)), pairedProduct, pairedProduct,
    ratio zG hG, ratio zH hH, inv_div_inv, mul_div_mul_comm, ← mul_assoc, phase_identity eqG eqH]

section Transport
open scoped CategoryTheory.MonObj
variable {T TH : CommGroupScheme (Spec (CommRingCat.of ℝ))}
  {G H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
local notation "bc" => CommGroupScheme.baseChange (algebraBaseMap ℝ ℂ)

set_option backward.isDefEq.respectTransparency false in
lemma rootValue_image (f : TH ⟶ T) (γH : Lie.AffinePoints TH.toGrp ℝ)
    (α : splitCharacters ℝ ℂ T) :
    rootValue (pointValues ℝ ℂ T (pointImage f γH)) α =
      rootValue (pointValues ℝ ℂ TH γH) (characterLattice.precompose ((bc).map f) α) := by
  suffices h : rationalBaseChangePoint ℝ ℂ T (pointImage f γH) =
      rationalBaseChangePoint ℝ ℂ TH γH ≫ (CommGroupScheme.groupHom ((bc).map f)).hom.hom by
    change (Lie.characterValue α (rationalBaseChangePoint ℝ ℂ T (pointImage f γH)) : ℂ) =
      (Lie.characterValue ((bc).map f ≫ α) (rationalBaseChangePoint ℝ ℂ TH γH) : ℂ)
    rw [Lie.characterValue_comp, h]
  apply (Lie.affineBaseChangeEquiv ℝ ℂ T.toGrp ℂ).injective
  rw [show CommGroupScheme.groupHom ((bc).map f) =
    (GroupScheme.baseChange (algebraBaseMap ℝ ℂ)).map (CommGroupScheme.groupHom f) from rfl]
  rw [affineBaseChangeEquiv_comp_baseChange, affineBaseChangeEquiv_rationalBaseChangePoint,
    affineBaseChangeEquiv_rationalBaseChangePoint, Lie.affineMap_apply, Lie.affineMap_apply,
    pointImage, Category.assoc]

set_option maxHeartbeats 800000 in
lemma weyl_transport {i : T.toGrp ⟶ G} {j : TH.toGrp ⟶ H} (f : TH ≅ T)
    (hi : (rootSet ℂ i).Finite) (hj : (rootSet ℂ j).Finite)
    (hf : ∀ β ∈ rootSet ℂ j, characterLattice.precompose ((bc).map f.inv) β ∈ rootSet ℂ i)
    (γH : Lie.AffinePoints TH.toGrp ℝ) :
    weylDiscriminant (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) (rootFinsetFrom ℂ i j f.hom)
      (pointValues ℝ ℂ T (pointImage f.hom γH)) =
    weylDiscriminant (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) (rootFinset ℂ j)
      (pointValues ℝ ℂ TH γH) := by
  classical
  let e := characterLattice.congr ((bc).mapIso f)
  have he : ∀ α, α ∈ rootFinsetFrom ℂ i j f.hom ↔ α ∈ rootSet ℂ i ∧ e.symm α ∈ rootSet ℂ j := by
    intro α
    rw [rootFinsetFrom, Finset.mem_filter, mem_rootFinset hi]
    rfl
  unfold weylDiscriminant
  congr 3
  refine Finset.prod_bij' (fun α _ => e.symm α) (fun β _ => e β) ?_ ?_
    (fun α _ => e.apply_symm_apply α) (fun β _ => e.symm_apply_apply β) ?_
  · intro α hα
    exact (mem_rootFinset hj).mpr ((he α).mp hα).2
  · intro β hβ
    have hb := (mem_rootFinset hj).mp hβ
    exact (he _).mpr ⟨hf _ hb, by rw [e.symm_apply_apply]; exact hb⟩
  · intro α _
    exact congrArg (· - 1) (rootValue_image f.hom γH α)

end Transport
end RealRoot

open RealRoot in
set_option maxHeartbeats 1000000 in
theorem realRootComparison : RealRootComparisonStatement := by
  classical
  intro T TH G H _ _ i j f hG hi hT hH hj hTH hf γH a χ ρ R RH γ ha hχ hc hreg
  have hfin := roots_baseChange_finite hG i hT
  have hR := rootFinset_isGaloisRootSet hG hi hT
  have hsub : RH ⊆ R := Finset.filter_subset _ _
  have hneg : ∀ α ∈ RH, -α ∈ RH := fun _ h => rootFinsetFrom_neg hfin
    (fun _ he => neg_mem_roots_baseChange hG hi hT he)
    (fun _ he => neg_mem_roots_baseChange hH hj hTH he) h
  have hγ := isRationalPoint_pointValues ℝ ℂ T (pointImage f.hom γH)
  have he := weyl_transport f hfin (roots_baseChange_finite hH j hTH) hf γH
  rw [deltaIIOf, deltaII_ratio ha hχ hγ hc hreg hR hsub hneg, deltaIVOf, ← he,
    weyl_eq ha hγ hc (Finset.Subset.refl R) hR.neg_mem, weyl_eq ha hγ hc hsub hneg]
  exact agrees_of_ratios _ _ (denominator_ne hreg (Finset.Subset.refl R))
    (denominator_ne hreg hsub)

end Langlands.Endoscopy.TransferFactor
