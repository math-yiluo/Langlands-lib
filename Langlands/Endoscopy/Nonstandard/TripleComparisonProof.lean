import Langlands.Endoscopy.Nonstandard.Triple

/-! # Reflections, cocharacters and rescalings for nonstandard triples -/

noncomputable section

open scoped TensorProduct
open Langlands.Ngo.Nonstandard
open RootPairing (weylGroup)

namespace Langlands.Endoscopy.Nonstandard

namespace TripleComparisonProof

private lemma pairing_rat (D : BasedDatum) (x : D.X) (y : D.Y) :
    D.pairing (ratMap D.X x) (ratMap D.Y y) = (D.datum.toLinearMap x y : ℚ) := by
  change (1 : ℚ) • ((1 : ℚ) • algebraMap ℤ ℚ (D.datum.toLinearMap x y)) = _
  simp

/-- The rationalized coreflection in the coroot of index `i`. -/
private lemma coreflection_rat (D : BasedDatum) (i : D.I) (y : D.YQ) :
    (D.datum.coreflection i).baseChange ℤ ℚ _ _ y =
      y - D.pairing (ratMap D.X (D.datum.root i)) y • ratMap D.Y (D.datum.coroot i) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy, add_smul]
      abel
  | tmul q y =>
      have he : q ⊗ₜ[ℤ] y = q • ratMap D.Y y := by
        change _ = q • ((1 : ℚ) ⊗ₜ[ℤ] y)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, map_smul, smul_eq_mul, mul_smul, ← smul_sub]
      congr 1
      change ratMap D.Y (D.datum.coreflection i y) = _
      rw [RootPairing.coreflection_apply, map_sub, map_smul, pairing_rat,
        Int.cast_smul_eq_zsmul]

private lemma ofIdx_weight (D : BasedDatum) (k : D.I) :
    (weylGroup.ofIdx D.datum k).val.weightEquiv = D.datum.reflection k :=
  RootPairing.Equiv.reflection_weightEquiv D.datum k

private lemma ofIdx_coweight (D : BasedDatum) (k : D.I) :
    (weylGroup.ofIdx D.datum k).val.coweightEquiv.symm = D.datum.coreflection k := by
  change (RootPairing.Equiv.reflection D.datum k).coweightEquiv.symm = _
  rw [RootPairing.Equiv.reflection_coweightEquiv]
  exact D.datum.coreflection_inv k

/-- Weyl group induction for a property of elements of the Weyl subgroup. -/
private lemma weyl_induction (D : BasedDatum) (p : D.datum.weylGroup → Prop)
    (hgen : ∀ i, p (weylGroup.ofIdx D.datum i)) (hone : p 1)
    (hmul : ∀ a c, p a → p c → p (a * c)) : ∀ a, p a := by
  rintro ⟨a, ha⟩
  exact weylGroup.induction D.datum (pred := fun w hw => p ⟨w, hw⟩) hgen hone
    (fun x y hx hy => hmul ⟨x, hx⟩ ⟨y, hy⟩) ha

/-- The rational weight action of the Weyl group is faithful. -/
private lemma eq_of_weight {D : BasedDatum} {v w : D.datum.weylGroup}
    (h : ∀ x, v.val.weightEquiv.baseChange ℤ ℚ _ _ x = w.val.weightEquiv.baseChange ℤ ℚ _ _ x) :
    v = w := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective D.datum
  apply LinearEquiv.ext
  intro x
  apply Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ
  exact h (ratMap D.X x)

private lemma coweight_one (D : BasedDatum) :
    (1 : D.datum.weylGroup).val.coweightEquiv.symm = 1 := by
  ext y
  apply (1 : D.datum.weylGroup).val.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

private lemma coweight_mul (D : BasedDatum) (a c : D.datum.weylGroup) :
    (a * c).val.coweightEquiv.symm = a.val.coweightEquiv.symm * c.val.coweightEquiv.symm := by
  ext y
  apply (a * c).val.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.mul_apply]
  change y = c.val.coweightEquiv (a.val.coweightEquiv _)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The left action of the Weyl group on rational cocharacters. -/
private def coAction (D : BasedDatum) : D.datum.weylGroup →* (D.YQ ≃ₗ[ℚ] D.YQ) where
  toFun w := w.val.coweightEquiv.symm.baseChange ℤ ℚ _ _
  map_one' := by rw [coweight_one, LinearEquiv.baseChange_one]
  map_mul' a c := by rw [coweight_mul, LinearEquiv.baseChange_mul]

variable {A B : BasedDatum}

private def CoPaired (ψ : Isogeny A B) (a : A.datum.weylGroup) (b : B.datum.weylGroup) : Prop :=
  ∀ y, ψ.push (coAction A a y) = coAction B b (ψ.push y)

private lemma coPaired_one (ψ : Isogeny A B) : CoPaired ψ 1 1 := by
  intro y
  rw [map_one, map_one]
  rfl

private lemma coPaired_mul {ψ : Isogeny A B} {a c : A.datum.weylGroup} {b d : B.datum.weylGroup}
    (h : CoPaired ψ a b) (k : CoPaired ψ c d) : CoPaired ψ (a * c) (b * d) := by
  intro y
  rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, h, k]

/-- Matched coroot reflections are intertwined by the cocharacter map. -/
private lemma coPaired_reflection (ψ : Isogeny A B) (i : A.I) (j : B.I) (q : ℚ)
    (hroot : ScalesRoot ψ i j q)
    (hcoroot : ψ.push (ratMap A.Y (A.datum.coroot i)) = q • ratMap B.Y (B.datum.coroot j)) :
    CoPaired ψ (weylGroup.ofIdx A.datum i) (weylGroup.ofIdx B.datum j) := by
  intro y
  change ψ.push ((weylGroup.ofIdx A.datum i).val.coweightEquiv.symm.baseChange ℤ ℚ _ _ y) =
    (weylGroup.ofIdx B.datum j).val.coweightEquiv.symm.baseChange ℤ ℚ _ _ (ψ.push y)
  rw [ofIdx_coweight, ofIdx_coweight, coreflection_rat, coreflection_rat, map_sub, map_smul,
    hcoroot, ← ψ.transpose, hroot.2, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul,
    mul_comm q]

private lemma matches_of_scales {ψ : Isogeny A B} {i : A.I} {j : B.I} {q : ℚ}
    (h : ScalesRoot ψ i j q) : MatchesRootLine ψ i j := by
  unfold MatchesRootLine
  rw [h.2]
  exact Submodule.span_singleton_smul_eq (Ne.isUnit h.1.ne') _

/-- An isomorphism intertwining the rational character actions sends the
reflection in a root to the reflection in any root on the matching line. -/
private lemma weyl_ofIdx (ψ : Isogeny A B) (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    (he : IntertwinesWeyl ψ e) {i : A.I} {j : B.I} (h : MatchesRootLine ψ i j) :
    e (weylGroup.ofIdx A.datum i) = weylGroup.ofIdx B.datum j := by
  apply eq_of_weight
  intro x
  apply ψ.pull.injective
  rw [← he (weylGroup.ofIdx A.datum i) x, ofIdx_weight, ofIdx_weight,
    reflectionComparison ψ i j h x]

private lemma coPaired_all (ψ : Isogeny A B) (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    (τ : B.I ≃ A.I) (b : B.I → ℚ)
    (hroot : ∀ i, ScalesRoot ψ (τ i) i (b i))
    (hcoroot : ∀ i,
      ψ.push (ratMap A.Y (A.datum.coroot (τ i))) = b i • ratMap B.Y (B.datum.coroot i))
    (hrefl : ∀ i, e (weylGroup.ofIdx A.datum (τ i)) = weylGroup.ofIdx B.datum i) :
    ∀ a, CoPaired ψ a (e a) := by
  refine weyl_induction A (fun a => CoPaired ψ a (e a)) (fun k => ?_) ?_
    (fun a c ha hc => ?_)
  · obtain ⟨i, rfl⟩ := τ.surjective k
    show CoPaired ψ (weylGroup.ofIdx A.datum (τ i)) (e (weylGroup.ofIdx A.datum (τ i)))
    rw [hrefl i]
    exact coPaired_reflection ψ (τ i) i (b i) (hroot i) (hcoroot i)
  · show CoPaired ψ 1 (e 1)
    rw [map_one]
    exact coPaired_one ψ
  · show CoPaired ψ (a * c) (e (a * c))
    rw [map_mul]
    exact coPaired_mul ha hc

end TripleComparisonProof

open TripleComparisonProof

/-- Waldspurger §1.7: the Weyl comparison of a triple matches the reflections,
intertwines the cocharacter actions and has reverse scales `c / b i`; nonzero
rescalings split by sign. -/
theorem tripleComparison : TripleComparisonStatement := by
  intro F K _ _ _ _ _
  refine ⟨fun {A B} T => ?_, fun {A B A' B'} S U => ?_⟩
  · have he : IntertwinesWeyl T.j T.weyl := (weylComparison T.j).exists.choose_spec
    have hrefl : ∀ i, T.weyl (weylGroup.ofIdx A.datum.datum (T.τ i)) =
        weylGroup.ofIdx B.datum.datum i :=
      fun i => weyl_ofIdx T.j T.weyl he (matches_of_scales (T.roots i))
    refine ⟨hrefl, fun w y => coPaired_all T.j T.weyl T.τ T.b T.roots T.coroots hrefl w y,
      fun c i => ?_⟩
    have hb : T.b i ≠ 0 := (T.roots i).1.ne'
    have h : T.j.push.symm (ratMap B.datum.Y (B.datum.datum.coroot i)) =
        (T.b i)⁻¹ • ratMap A.datum.Y (A.datum.datum.coroot (T.τ i)) := by
      rw [LinearEquiv.symm_apply_eq, map_smul, T.coroots i, smul_smul, inv_mul_cancel₀ hb,
        one_smul]
    rw [h, smul_smul, div_eq_mul_inv]
  · constructor
    · rintro ⟨c, hc, h⟩
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · exact Or.inr ⟨-c, neg_pos.mpr hneg, by rwa [neg_neg]⟩
      · exact Or.inl ⟨c, hpos, h⟩
    · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
      · exact ⟨c, hc.ne', h⟩
      · exact ⟨-c, neg_ne_zero.mpr hc.ne', h⟩

end Langlands.Endoscopy.Nonstandard
