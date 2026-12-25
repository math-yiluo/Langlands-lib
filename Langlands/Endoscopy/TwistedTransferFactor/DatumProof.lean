import Langlands.Endoscopy.TwistedTransferFactor.Datum
import Mathlib.Tactic.Group

/-! # Proof of the matrix correspondence for twisted endoscopic data

`datumCorrespondence` proves `DatumCorrespondenceStatement`. Closedness of the image subgroup in
the L-group, a field of `Data.EndoscopicDatum` that is not among the image conditions, is
`closed_of_section`: it divides out the continuous section and uses that the identity component
of the fixed subgroup is closed in that subgroup. -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor
open Parameter Generic Data
open scoped Pointwise

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n}

private theorem component_cut {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    (hx : x ∈ S) : ∃ E : Set X, IsClosed E ∧ connectedComponentIn S x = S ∩ E := by
  obtain ⟨E, hE, he⟩ := (isClosed_induced_iff (f := (Subtype.val : S → X))).mp
    (isClosed_connectedComponent (x := (⟨x, hx⟩ : S)))
  exact ⟨E, hE, by rw [connectedComponentIn_eq_image hx, ← he,
    Set.image_preimage_eq_range_inter, Subtype.range_val]⟩

private theorem closed_of_section {C : Subgroup (ComplexGL L.n × W)} {s : ComplexGL L.n}
    (hle : C ≤ L.group) (c : W →* ComplexGL L.n × W) (hc : Continuous c)
    (hs : ∀ w, c w ∈ C ∧ (c w).2 = w)
    (hd : {g | (g, (1 : W)) ∈ C} = connectedComponentIn {g | g ∈ L.dual ∧ s * g = g * s} 1) :
    IsClosed {x : L.group | x.val ∈ C} := by
  let f : L.group → ComplexGL L.n := fun x => x.val.1 * (c x.val.2).1⁻¹
  have hcont : Continuous f := continuous_subtype_val.fst.mul
    (hc.comp continuous_subtype_val.snd).fst.inv
  have hf (x : L.group) : (f x, (1 : W)) = x.val * (c x.val.2)⁻¹ := by
    refine Prod.ext rfl ?_
    simp [(hs x.val.2).2]
  have hdual (x : L.group) : f x ∈ L.dual := by
    change (f x, (1 : W)) ∈ L.group
    rw [hf]
    exact L.group.mul_mem x.property (L.group.inv_mem (hle (hs _).1))
  obtain ⟨E, hE, he⟩ := component_cut (S := {g | g ∈ L.dual ∧ s * g = g * s})
    (x := 1) ⟨L.dual.one_mem, by simp⟩
  rw [he] at hd
  have hset : {x : L.group | x.val ∈ C} = {x | s * f x = f x * s} ∩ f ⁻¹' E := by
    ext x
    change x.val ∈ C ↔ s * f x = f x * s ∧ f x ∈ E
    rw [← C.mul_mem_cancel_right (C.inv_mem (hs x.val.2).1), ← hf]
    change f x ∈ {g | (g, (1 : W)) ∈ C} ↔ _
    rw [hd]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hdual, true_and]
  rw [hset]
  exact (isClosed_eq (continuous_const.mul hcont) (hcont.mul continuous_const)).inter
    (hE.preimage hcont)

omit [TopologicalSpace W] in
private theorem conj_twist (L : TwistedMatrixLGroup W) (s g : ComplexGL L.n) :
    s * dualTwist L g * s⁻¹ = (s * L.twist) * g * (s * L.twist)⁻¹ := by
  simp only [dualTwist, mul_inv_rev, mul_assoc]

omit [TopologicalSpace W] in
private theorem fixed_eq (L : TwistedMatrixLGroup W) (s : ComplexGL L.n) :
    {g | g ∈ L.dual ∧ s * dualTwist L g * s⁻¹ = g} =
      {g | g ∈ L.dual ∧ (s * L.twist) * g = g * (s * L.twist)} := by
  ext g
  simp only [Set.mem_ofPred_eq, conj_twist, mul_inv_eq_iff_eq_mul]

private theorem datum_conj (D : EndoscopicDatum L a) (x) (hx : x ∈ D.group) :
    D.s * x.1 * D.s⁻¹ = D.cocycle x.2 * x.1 := congrArg Prod.fst (D.conj x hx)

private theorem unique_data {D E : EndoscopicDatum L a}
    (hg : D.group = E.group) (hs : D.s = E.s) : D = E := by
  have hc : D.cocycle = E.cocycle := by
    obtain ⟨c, _, h⟩ := D.split
    funext w
    have hD := datum_conj D (c w) (h w).1
    have hE := datum_conj E (c w) (hg ▸ (h w).1)
    rw [hs, (h w).2] at hD
    rw [(h w).2] at hE
    exact mul_right_cancel (hD.symm.trans hE)
  cases D
  cases E
  dsimp only at hg hs hc
  subst_vars
  rfl

private theorem image_iff (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) C s :
    IsDatumImage L a C s ↔ ∃! D : EndoscopicDatum L a, D.group = C ∧ D.s = s * L.twist := by
  constructor
  · rintro ⟨hle, ⟨c, hc, hs⟩, hmem, hss, ⟨b, hb, hco, hi⟩, hd⟩
    rw [fixed_eq] at hd
    let D : EndoscopicDatum L a := {
      group := C
      le := hle
      isClosed := closed_of_section hle c hc hs hd
      s := s * L.twist
      s_mem := by simpa using hmem
      semisimple := hss
      dual_eq := hd
      split := ⟨c, hc, hs⟩
      cocycle := b
      isCocycle := hb
      cohomologous := hco
      conj := by
        intro x hx
        apply Prod.ext
        · exact (conj_twist L s x.1).symm.trans (hi x hx)
        · simp }
    exact ⟨D, ⟨rfl, rfl⟩, fun _ h => unique_data h.1 h.2⟩
  · rintro ⟨D, ⟨rfl, h⟩, _⟩
    refine ⟨D.le, D.split, ?_, h ▸ D.semisimple, ⟨D.cocycle, D.isCocycle, D.cohomologous, ?_⟩, ?_⟩
    · simpa [h] using D.s_mem
    · intro x hx
      rw [conj_twist, ← h]
      exact datum_conj D x hx
    · rw [fixed_eq, ← h]
      exact D.dual_eq

/-- The local matrix correspondence of Kottwitz–Shelstad §2.1 in image coordinates: unique
encoding of the datum by its image subgroup and twisted element, adjustment to the fixed central
cocycle, and equality of the two isomorphism tests. -/
theorem datumCorrespondence : DatumCorrespondenceStatement.{u} := by
  intro W _ _ L a ha
  refine ⟨image_iff L a, ?_, ?_⟩
  · intro D
    obtain ⟨z, hz, h⟩ := D.cohomologous
    refine ⟨z, hz, ?_⟩
    intro x hx
    have hcomm : a x.2 * z = z * a x.2 := hz.2 (a x.2) (ha.2.1 x.2).1
    calc
      _ = z⁻¹ * (D.s * x.1 * D.s⁻¹) * z := by unfold dualTwist; group
      _ = z⁻¹ * (a x.2 * z) * (x.1 * z⁻¹) * z := by
        rw [datum_conj D x hx, h x (D.le hx)]
        group
      _ = _ := by rw [hcomm]; group
  · intro D E x
    unfold IsImageIsomorphism EndoscopicDatum.IsEquivalence
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun z =>
      and_congr_right fun _ => ?_
    have heq : x * (D.s * L.twist⁻¹) * dualTwist L x⁻¹ = (x * D.s * x⁻¹) * L.twist⁻¹ := by
      unfold dualTwist
      group
    rw [heq, ← mul_assoc z E.s, mul_left_inj]

end Langlands.Endoscopy.TwistedTransferFactor
