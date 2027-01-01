import Langlands.Endoscopy.Cover.Levi.BaerCoordinates
import Langlands.Endoscopy.Cover.AdmissibleCharacterProof

/-! # Recovering coordinates on each signed orbit -/

noncomputable section
open AlgebraicGeometry Langlands.GroupScheme Topology
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

namespace CoverDatum
open TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

private abbrev tr (s : Gal(K/F)) := Units.map (s : K →* K)

/-- Transport of a field unit depends only on the image of its index. -/
private theorem tr_eq {a : R} {x : Kˣ} (hx : x ∈ D.fieldUnits a)
    {s t : Gal(K/F)} (h : D.act s a = D.act t a) : tr s x = tr t x := by
  have ht : D.act (t⁻¹ * s) a = a := by
    rw [map_mul, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact Units.ext ((t.apply_symm_apply (s (x : K))).symm.trans (congrArg t (hx _ ht)))

private theorem tr_swap {a : R} {t : Gal(K/F)} (ht : D.act t a = D.neg a)
    (s : Gal(K/F)) : D.act (s * t * s⁻¹) (D.act s a) = D.neg (D.act s a) := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Equiv.Perm.mul_apply,
    ht, D.commute]

private theorem symm_act (s : Gal(K/F)) (a : R) : D.Symmetric (D.act s a) ↔ D.Symmetric a := by
  constructor
  · rintro ⟨t, ht⟩
    have h := D.tr_swap ht s⁻¹
    rw [← Equiv.Perm.mul_apply (D.act s⁻¹), ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply] at h
    exact ⟨_, h⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, D.tr_swap ht s⟩

private theorem tr_norm {a : R} {x : Kˣ} (hx : D.IsNorm a x) (s : Gal(K/F)) :
    D.IsNorm (D.act s a) (tr s x) := by
  obtain ⟨y, hy, t, ht, he⟩ := hx
  refine ⟨tr s y, ?_, s * t * s⁻¹, D.tr_swap ht s, ?_⟩
  · intro u hu
    exact congrArg Units.val (D.tr_eq hy (s := u * s) (t := s)
      (by rw [map_mul, Equiv.Perm.mul_apply, hu]))
  · change s (x : K) = s (y : K) * s (t (s.symm (s (y : K))))
    rw [he, map_mul, AlgEquiv.symm_apply_apply]

private theorem tr_sign (a : R) (x : Kˣ) (s : Gal(K/F)) :
    D.normSign (D.act s a) (tr s x) = D.normSign a x := by
  have h : D.IsNorm (D.act s a) (tr s x) ↔ D.IsNorm a x := by
    refine ⟨fun H => ?_, fun H => D.tr_norm H s⟩
    have ht := D.tr_norm H s⁻¹
    have he : tr s⁻¹ (tr s x) = x := Units.ext (s.symm_apply_apply _)
    rwa [he, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at ht
  simp only [normSign, D.symm_act, h]

/-- On a symmetric orbit negation is already covered by Galois invariance. -/
private theorem by_orbit {f : R → ℂˣ} (g : ∀ s a, f (D.act s a) = f a)
    (n : ∀ a, ¬ D.Symmetric a → f (D.neg a) = f a) : D.ConstantOnOrbits f := by
  rintro a b ⟨s, h | h⟩
  · rw [← h, g]
  · rw [← g s a, h]
    by_cases hb : D.Symmetric b
    · rw [← hb.choose_spec, g]
    · exact n b hb

private theorem full_const (p : D.fullLifts) :
    D.ConstantOnOrbits (fun a => D.normSign a (p.val.2 a)) ∧
      ∀ χ, D.IsCharacterFamily χ → D.ConstantOnOrbits (fun a => χ a (p.val.2 a)) := by
  have hn (a : R) (ha : ¬D.Symmetric a) : ¬D.Symmetric (D.neg a) := by
    rintro ⟨s, hs⟩
    rw [D.commute] at hs
    exact ha ⟨s, D.invol.injective hs⟩
  have mem (a : R) : p.val.2 a ∈ D.fieldUnits a := by
    intro s hs
    exact congrArg Units.val ((p.property.1 s a).symm.trans (by rw [hs]))
  constructor
  · apply D.by_orbit
    · intro s a
      rw [p.property.1]
      exact D.tr_sign a _ s
    · intro a ha
      simp only [normSign, hn a ha, ha, ↓reduceIte]
  · intro χ hχ
    apply D.by_orbit
    · intro s a
      rw [p.property.1, hχ.galois s a _ (mem a)]
    · intro a ha
      have hi : p.val.2 (D.neg a) = (p.val.2 a)⁻¹ := by
        rw [p.property.2.2 a ha, p.property.2.2 _ (hn a ha)]
        change pointValues F K T _ (.ofAdd (D.label (D.neg a))) =
          (pointValues F K T _ (.ofAdd (D.label a)))⁻¹
        rw [D.negative, ofAdd_neg, map_inv]
      have hi' := (D.fieldUnits a).inv_mem (mem a)
      have hu := hχ.map_mul a _ hi' _ (mem a)
      rw [inv_mul_cancel, hχ.one] at hu
      rw [hi, hχ.neg a _ hi', eq_inv_of_mul_eq_one_left hu.symm, inv_inv]

private abbrev orb (a : R) : D.Orbit := Quotient.mk D.signedRel a

/-- In a symmetric orbit every index is a Galois translate of the representative. -/
private theorem can_reach (a : R) (ha : D.Symmetric a) :
    ∃ s, D.act s (D.orb a).out = a := by
  obtain ⟨s, h | h⟩ := (Quotient.exact (Quotient.out_eq (D.orb a)) :
    D.signedRel.r (D.orb a).out a)
  · exact ⟨s, h⟩
  · refine ⟨ha.choose * s, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, h, D.commute, ha.choose_spec, D.invol]

/-- Recover Galois translates from the sampled value. The other half of
an asymmetric orbit has its value prescribed by the base. -/
private def expandAt (p : D.lifts) (a : R) : Kˣ :=
  if h : ∃ s, D.act s (D.orb a).out = a then tr h.choose (p.val.2 (D.orb a))
  else D.value a p.val.1

private theorem expand_at_act (p : D.lifts) (O : D.Orbit) (s : Gal(K/F)) :
    D.expandAt p (D.act s O.out) = tr s (p.val.2 O) := by
  have h : D.orb (D.act s O.out) = O :=
    (show D.orb O.out = D.orb (D.act s O.out) from Quotient.sound ⟨s, Or.inl rfl⟩).symm.trans O.out_eq
  unfold expandAt
  have H : ∃ t, D.act t O.out = D.act s O.out := ⟨s, rfl⟩
  rw [h, dite_eq_left H]
  exact D.tr_eq (p.property O).1 H.choose_spec

private theorem expand_out (p : D.lifts) (O : D.Orbit) : D.expandAt p O.out = p.val.2 O := by
  have h := D.expand_at_act p O 1
  rw [map_one, Equiv.Perm.one_apply] at h
  exact h

private theorem expand_asym (p : D.lifts) (a : R) (ha : ¬D.Symmetric a) :
    D.expandAt p a = D.value a p.val.1 := by
  by_cases h : ∃ s, D.act s (D.orb a).out = a
  · let O := D.orb a
    have hs : D.act h.choose O.out = a := h.choose_spec
    have hO : ¬D.Symmetric O.out := fun H => ha (hs ▸ (D.symm_act _ _).mpr H)
    have he := (p.property O).2
    rw [orbitMap, dite_eq_right hO, MonoidHom.id_apply] at he
    rw [← hs, D.expand_at_act, he]
    exact Units.ext (D.value_galois _ _ _).symm
  · rw [expandAt, dite_eq_right h]

private def expandLift (p : D.lifts) : D.fullLifts := by
  refine ⟨(p.val.1, D.expandAt p), ?_, ?_, D.expand_asym p⟩
  · intro s a
    change D.expandAt p (D.act s a) = tr s (D.expandAt p a)
    by_cases ha : D.Symmetric a
    · obtain ⟨t, ht⟩ := D.can_reach a ha
      let O := D.orb a
      have he : D.act t O.out = a := ht
      rw [← he, ← Equiv.Perm.mul_apply, ← map_mul, D.expand_at_act, D.expand_at_act]
      rfl
    · rw [D.expand_asym _ _ ha, D.expand_asym _ _ (mt (D.symm_act _ _).mp ha)]
      exact Units.ext (D.value_galois _ _ _)
  · intro a ha
    obtain ⟨s, hs⟩ := D.can_reach a ha
    let O := D.orb a
    have he : D.act s O.out = a := hs
    have hO : D.Symmetric O.out := (D.symm_act s _).mp (he.symm ▸ ha)
    have h := (p.property O).2
    rw [orbitMap, dite_eq_left hO] at h
    change p.val.2 O / tr hO.choose (p.val.2 O) = D.value O.out p.val.1 at h
    change D.expandAt p a / D.expandAt p (D.neg a) = D.value a p.val.1
    rw [← he, ← D.commute, ← hO.choose_spec, ← Equiv.Perm.mul_apply, ← map_mul,
      D.expand_at_act, D.expand_at_act]
    have hh := congrArg (tr s) h
    rw [map_div] at hh
    exact hh.trans (Units.ext (D.value_galois _ _ _).symm)

private theorem sample_expand (p : D.lifts) : D.sampleLift (D.expandLift p) = p :=
  Subtype.ext (Prod.ext rfl (funext (D.expand_out p)))

private theorem expand_sample (p : D.fullLifts) : D.expandLift (D.sampleLift p) = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
  change D.expandAt (D.sampleLift p) a = p.val.2 a
  by_cases ha : D.Symmetric a
  · obtain ⟨s, hs⟩ := D.can_reach a ha
    let O := D.orb a
    have he : D.act s O.out = a := hs
    rw [← he, D.expand_at_act, p.property.1]
    rfl
  · rw [D.expand_asym _ _ ha, p.property.2.2 _ ha]
    rfl

end CoverDatum

open CoverDatum

/-- Kaletha's full tuples give coordinates for the signed orbit construction. -/
theorem baerCoordinates : BaerCoordinatesStatement.{u,v} := by
  intro F K _ _ _ _ _ _ T hT R _ D
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  let : CompleteSpace F := IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace F
  let : IsTopologicalGroup (Lie.AffinePoints T.toGrp F) :=
    affinePointsIsTopologicalGroup T.toGrp (CommAlgCat.of F F)
  have hc : Continuous D.sampleLift := by
    refine IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun O => ?_))
    exact (continuous_apply O.out).comp (continuous_snd.comp continuous_subtype_val)
  have hi : Continuous D.expandLift := by
    refine IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun a => ?_))
    change Continuous fun p : D.lifts => D.expandAt p a
    unfold expandAt
    by_cases h : ∃ s, D.act s (D.orb a).out = a
    · simp only [dite_eq_left h]
      have hs : Continuous h.choose := h.choose.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
      apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
      exact hs.comp (Units.continuous_val.comp ((continuous_apply (D.orb a)).comp
        (continuous_snd.comp continuous_subtype_val)))
    · simp only [dite_eq_right h]
      exact (D.continuous_value a).comp (continuous_fst.comp continuous_subtype_val)
  let e : D.fullLifts ≃ₜ* D.lifts := {
    toFun := D.sampleLift
    invFun := D.expandLift
    left_inv := D.expand_sample
    right_inv := D.sample_expand
    map_mul' := map_mul _
    continuous_toFun := hc
    continuous_invFun := hi }
  refine ⟨⟨e, fun _ => rfl⟩, ?_, D.full_const⟩
  have hq : IsOpenQuotientMap D.sampleLift :=
    ⟨e.surjective, hc, e.toHomeomorph.isOpenMap⟩
  exact (QuotientGroup.isOpenQuotientMap_mk (N := D.relations)).comp
    (IsOpenQuotientMap.id.prodMap hq)

end Langlands.Endoscopy.Cover
