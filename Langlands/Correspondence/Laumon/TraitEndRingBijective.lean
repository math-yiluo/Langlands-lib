import Langlands.Correspondence.Laumon.StrictTargetTrait
import Langlands.FieldTheory.SemilinearSeparableClosure

/-!
# Compatible extensions of an automorphism of the end trait are bijective

Let `ν` be an automorphism of the end ring fixing the constants `k`, and `νF` an automorphism of
the end field extending it. Ring endomorphisms `νΩ` of the separable generic closure, `νK` of
the maximal unramified subextension, `νs` of the strict ring and `τ` of the strict residue ring
that are compatible with `νF` (and with each other) are bijective; for `τ` this uses that `ν`
sends the uniformizer to a unit multiple of itself, here `ν t = -t`.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

/-- `endUnramifiedField k → endGenericClosure k` after `endField k → endUnramifiedField k` is the
algebra map of the separable generic closure. -/
theorem algebraMap_unramified_comp_inclusion :
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp (endUnramifiedInclusion k) =
      algebraMap (endField k) (endGenericClosure k) :=
  RingHom.ext fun _ => rfl

/-- A ring endomorphism of the separable generic closure that is semilinear for an automorphism
of the end field is bijective. -/
theorem bijective_genericClosure (νF : endField k ≃+* endField k)
    (νΩ : endGenericClosure k →+* endGenericClosure k)
    (h : νΩ.comp (algebraMap (endField k) (endGenericClosure k)) =
      (algebraMap (endField k) (endGenericClosure k)).comp νF.toRingHom) :
    Function.Bijective νΩ :=
  haveI : IsSepClosed (endGenericClosure k) :=
    IsSepClosure.sep_closed (endField k) (K := endGenericClosure k)
  Langlands.FieldTheory.bijective_of_comp_algebraMap νF νΩ h

/-- A ring endomorphism of the separable generic closure fixing the constants `k` maps
`endConstants k`, the relative algebraic closure of `k` in the separable generic closure (its
elements integral over `k`), into itself. -/
theorem map_mem_endConstants (μ : endGenericClosure k →+* endGenericClosure k)
    (hμ : ∀ c : k, μ (algebraMap (endField k) (endGenericClosure k) (endConstantHom k c)) =
      algebraMap (endField k) (endGenericClosure k) (endConstantHom k c))
    {x : endGenericClosure k} (hx : x ∈ endConstants k) : μ x ∈ endConstants k := by
  let := endClosureConstantAlgebra k
  let μk : endGenericClosure k →ₐ[k] endGenericClosure k :=
    { μ with commutes' := hμ }
  change IsIntegral k (μk x)
  exact IsIntegral.map μk hx

/-- A ring endomorphism of the separable generic closure that maps the end field into itself and
the constants `endConstants k` into themselves maps the maximal unramified subextension into
itself. -/
theorem map_mem_endUnramifiedField (μF : endField k →+* endField k)
    (μ : endGenericClosure k →+* endGenericClosure k)
    (hF : μ.comp (algebraMap (endField k) (endGenericClosure k)) =
      (algebraMap (endField k) (endGenericClosure k)).comp μF)
    (hc : ∀ x ∈ endConstants k, μ x ∈ endConstants k)
    {x : endGenericClosure k} (hx : x ∈ endUnramifiedField k) : μ x ∈ endUnramifiedField k := by
  have hle : (IntermediateField.adjoin (endField k)
      (endConstants k : Set (endGenericClosure k))).toSubfield ≤
      (endUnramifiedField k).toSubfield.comap μ := by
    refine IntermediateField.adjoin_le_subfield (endField k) _ ?_ ?_
    · rintro _ ⟨a, rfl⟩
      change μ (algebraMap (endField k) (endGenericClosure k) a) ∈ endUnramifiedField k
      rw [show μ (algebraMap (endField k) (endGenericClosure k) a) =
          algebraMap (endField k) (endGenericClosure k) (μF a) from RingHom.congr_fun hF a]
      exact (endUnramifiedField k).algebraMap_mem _
    · intro c hc'
      exact IntermediateField.subset_adjoin _ _ (hc c hc')
  exact hle hx

/-- Let `μK` be a bijective ring endomorphism of the maximal unramified subextension that is
semilinear over an automorphism `ν` of the end ring. If `μK w` lies in the strict ring (the
integral closure of the end ring), so does `w`. -/
theorem mem_endStrictRing_of_map (ν : endRing k ≃+* endRing k)
    (μK : endUnramifiedField k →+* endUnramifiedField k) (hμ : Function.Bijective μK)
    (hR : ∀ r : endRing k, μK (endUnramifiedInclusion k r) = endUnramifiedInclusion k (ν r))
    {w : endUnramifiedField k} (hw : μK w ∈ endStrictRing k) : w ∈ endStrictRing k := by
  let := endStrictAlgebra k
  let e := RingEquiv.ofBijective μK hμ
  have h : (algebraMap (endRing k) (endUnramifiedField k)).comp ν.symm.toRingHom =
      e.symm.toRingHom.comp (algebraMap (endRing k) (endUnramifiedField k)) := by
    refine RingHom.ext fun r => ?_
    change endUnramifiedInclusion k (ν.symm r) = e.symm (endUnramifiedInclusion k r)
    rw [e.eq_symm_apply]
    change μK (endUnramifiedInclusion k (ν.symm r)) = _
    rw [hR, RingEquiv.apply_symm_apply]
  have hint : IsIntegral (endRing k) (e.symm (μK w)) :=
    IsIntegral.map_of_comp_eq ν.symm.toRingHom e.symm.toRingHom h hw
  have hew : e.symm (μK w) = w := e.symm_apply_eq.mpr rfl
  rw [hew] at hint
  exact hint

section Compatible

variable (ν : endRing k ≃+* endRing k)
  (hνc : ∀ c : k, ν (endConstantHom k c) = endConstantHom k c)
  (νF : endField k ≃+* endField k) (hνF : ∀ r : endRing k, νF r = ν r)
  (νs : endStrictRing k →+* endStrictRing k)
  (νK : endUnramifiedField k →+* endUnramifiedField k)
  (νΩ : endGenericClosure k →+* endGenericClosure k)
  (τ : strictResidueRing k →+* strictResidueRing k)
  (hs : νs.comp (endStrictRingHom k) = (endStrictRingHom k).comp ν.toRingHom)
  (hK : νK.comp (endStrictRing k).subtype = (endStrictRing k).subtype.comp νs)
  (hΩ : νΩ.comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) =
    (algebraMap (endUnramifiedField k) (endGenericClosure k)).comp νK)
  (hτ : τ.comp (strictResidue k) = (strictResidue k).comp νs)
  (hF : νK.comp (endUnramifiedInclusion k) = (endUnramifiedInclusion k).comp νF.toRingHom)

include hΩ hF in
/-- `νΩ` is semilinear for `νF`. -/
theorem genericClosure_comp_algebraMap :
    νΩ.comp (algebraMap (endField k) (endGenericClosure k)) =
      (algebraMap (endField k) (endGenericClosure k)).comp νF.toRingHom := by
  rw [← algebraMap_unramified_comp_inclusion, ← RingHom.comp_assoc, hΩ, RingHom.comp_assoc, hF,
    ← RingHom.comp_assoc]

include hΩ hF in
/-- The extension `νΩ` to the separable generic closure is bijective. -/
theorem bijective_genericClosure_of_compatible : Function.Bijective νΩ :=
  bijective_genericClosure νF νΩ (genericClosure_comp_algebraMap νF νK νΩ hΩ hF)

include hνc hνF hΩ hF in
/-- `νΩ` fixes the constants `k`. -/
theorem genericClosure_fixes_constants (c : k) :
    νΩ (algebraMap (endField k) (endGenericClosure k) (endConstantHom k c)) =
      algebraMap (endField k) (endGenericClosure k) (endConstantHom k c) := by
  rw [show νΩ (algebraMap (endField k) (endGenericClosure k) (endConstantHom k c)) =
      algebraMap (endField k) (endGenericClosure k) (νF (endConstantHom k c)) from
    RingHom.congr_fun (genericClosure_comp_algebraMap νF νK νΩ hΩ hF) _, hνF, hνc]

include hνc hνF hΩ hF in
/-- The extension `νK` to the maximal unramified subextension is bijective. -/
theorem bijective_unramified_of_compatible : Function.Bijective νK := by
  refine ⟨νK.injective, fun z => ?_⟩
  let μ := RingEquiv.ofBijective νΩ (bijective_genericClosure_of_compatible νF νK νΩ hΩ hF)
  have hμ : ∀ y, μ y = νΩ y := fun _ => rfl
  have hfix : ∀ c : k, μ.symm (algebraMap (endField k) (endGenericClosure k) (endConstantHom k c)) =
      algebraMap (endField k) (endGenericClosure k) (endConstantHom k c) := fun c =>
    μ.symm_apply_eq.mpr (genericClosure_fixes_constants ν hνc νF hνF νK νΩ hΩ hF c).symm
  have hsymmF : μ.symm.toRingHom.comp (algebraMap (endField k) (endGenericClosure k)) =
      (algebraMap (endField k) (endGenericClosure k)).comp νF.symm.toRingHom := by
    refine RingHom.ext fun a => ?_
    change μ.symm (algebraMap (endField k) (endGenericClosure k) a) =
      algebraMap (endField k) (endGenericClosure k) (νF.symm a)
    rw [μ.symm_apply_eq, hμ]
    change _ = (νΩ.comp (algebraMap (endField k) (endGenericClosure k))) (νF.symm a)
    rw [genericClosure_comp_algebraMap νF νK νΩ hΩ hF]
    simp
  have hw : μ.symm z ∈ endUnramifiedField k :=
    map_mem_endUnramifiedField νF.symm.toRingHom μ.symm.toRingHom hsymmF
      (fun x hx => map_mem_endConstants μ.symm.toRingHom hfix hx) z.2
  refine ⟨⟨μ.symm z, hw⟩, Subtype.ext ?_⟩
  have h := RingHom.congr_fun hΩ ⟨μ.symm z, hw⟩
  change νΩ (μ.symm z) = ((νK ⟨μ.symm z, hw⟩ : endUnramifiedField k) : endGenericClosure k) at h
  rw [← h, ← hμ, μ.apply_symm_apply]

include hνF hF in
/-- `νK` is semilinear for `ν` over the end ring. -/
theorem unramified_comp_algebraMap (r : endRing k) :
    νK (endUnramifiedInclusion k r) = endUnramifiedInclusion k (ν r) := by
  rw [show νK (endUnramifiedInclusion k r) = endUnramifiedInclusion k (νF r) from
    RingHom.congr_fun hF (r : endField k), hνF]

include hνc hνF hK hΩ hF in
/-- The extension `νs` to the strict ring is bijective. -/
theorem bijective_strict_of_compatible : Function.Bijective νs := by
  have hbK := bijective_unramified_of_compatible ν hνc νF hνF νK νΩ hΩ hF
  have hsub : ∀ x : endStrictRing k,
      ((νs x : endStrictRing k) : endUnramifiedField k) = νK (x : endUnramifiedField k) :=
    fun x => (RingHom.congr_fun hK x).symm
  constructor
  · intro a b hab
    exact Subtype.ext (hbK.1 ((hsub a).symm.trans ((congrArg Subtype.val hab).trans (hsub b))))
  · intro z
    obtain ⟨w, hw⟩ := hbK.2 (z : endUnramifiedField k)
    have hint : w ∈ endStrictRing k :=
      mem_endStrictRing_of_map ν νK hbK (unramified_comp_algebraMap ν νF hνF νK hF)
        (hw ▸ z.2)
    exact ⟨⟨w, hint⟩, Subtype.ext ((hsub _).trans hw)⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
include hνc hνF hs hK hΩ hτ hF in
/-- The extension `τ` to the strict residue ring is bijective when `ν t = -t`. -/
theorem bijective_residue_of_compatible
    (ht : ν (endUniformizer k .zero) = -endUniformizer k .zero) : Function.Bijective τ := by
  have hbs := bijective_strict_of_compatible ν hνc νF hνF νs νK νΩ hK hΩ hF
  have hπ : Function.Surjective (strictResidue k) := Ideal.Quotient.mk_surjective
  have h1 : νs (strictUniformizer k) = endStrictRingHom k (ν (endUniformizer k .zero)) :=
    RingHom.congr_fun hs (endUniformizer k .zero)
  have h2 : endStrictRingHom k (ν (endUniformizer k .zero)) = -strictUniformizer k := by
    rw [ht]
    exact RingHom.map_neg (endStrictRingHom k) (endUniformizer k .zero)
  have hνt : νs (-strictUniformizer k) = strictUniformizer k :=
    (RingHom.map_neg νs _).trans ((congrArg Neg.neg (h1.trans h2)).trans (neg_neg _))
  have hτπ : ∀ b, τ (strictResidue k b) = strictResidue k (νs b) :=
    fun b => RingHom.congr_fun hτ b
  constructor
  · intro a a' haa
    obtain ⟨b, rfl⟩ := hπ a
    obtain ⟨b', rfl⟩ := hπ a'
    rw [hτπ, hτπ] at haa
    have hmem : νs b - νs b' ∈ strictMaximalIdeal k := Ideal.Quotient.eq.mp haa
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    obtain ⟨d, rfl⟩ := hbs.2 c
    have hbb : b - b' = d * -strictUniformizer k := by
      apply hbs.1
      exact (RingHom.map_sub νs b b').trans (hc.symm.trans
        ((congrArg (νs d * ·) hνt.symm).trans (RingHom.map_mul νs d _).symm))
    exact Ideal.Quotient.eq.mpr (hbb ▸ Ideal.mul_mem_left _ _ (neg_mem (Ideal.subset_span rfl)))
  · intro z
    obtain ⟨b, rfl⟩ := hπ z
    obtain ⟨a, rfl⟩ := hbs.2 b
    exact ⟨strictResidue k a, hτπ a⟩

end Compatible

end Langlands.Henniart.Laumon
