import Langlands.Stabilization.Descent.DescentConjugacy

/-! # Transport of double classes to a rational representative -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Field StableParameters Endoscopy.TwistedConjugacy

namespace DescentConjugacy.Chart

variable {F : Type} [Field F] {A : Coordinates F} {H : Chambers A} {p : Pair A}
  {Γ I G : Type} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
  [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
  [MulDistribMulAction (absoluteGaloisGroup F) G]
  {D : DescentInclusion Γ I G} {y : D.Y} (T : Chart H p D y)

include T in
private lemma fixed (g : G) : g ∈ fixedGroup (absoluteGaloisGroup F) G ↔ g ∈ fixedGroup Γ G := by
  constructor
  · intro h σ
    obtain ⟨τ, rfl⟩ := T.onto σ
    rw [← T.action, h τ]
  · intro h σ
    rw [T.action, h (T.ρ σ)]

private lemma translate (g : G) : y.val * g ∈ D.Y ↔ g ∈ T.E.Y := by
  have local_eq (σ : absoluteGaloisGroup F) :
      boundary (absoluteGaloisGroup F) g σ ∈ T.E.j.range ↔
      boundary Γ (y.val * g) (T.ρ σ) ∈ D.j.range := by
    rw [T.change]
    have e : boundary Γ (y.val * g) (T.ρ σ) =
        y.val * boundary (absoluteGaloisGroup F) g σ * y.val⁻¹ * boundary Γ y.val (T.ρ σ) := by
      simp only [boundary, T.action, smul_mul']
      group
    rw [e, D.j.range.mul_mem_cancel_right (y.property (T.ρ σ))]
  constructor
  · exact fun h σ => (local_eq σ).mpr (h _)
  · intro h σ
    obtain ⟨τ, rfl⟩ := T.onto σ
    exact (local_eq τ).mp (h _)

private abbrev dc (z : D.Y) :=
  DoubleCoset.mk T.E.j.range (fixedGroup (absoluteGaloisGroup F) G) (y.val⁻¹ * z.val)

private lemma same (x z : D.Y) : D.doubleClass x = D.doubleClass z ↔ T.dc x = T.dc z := by
  unfold DescentInclusion.doubleClass
  rw [DoubleCoset.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨a, ha, g, hg, e⟩
    refine ⟨y.val⁻¹ * a * y.val, (T.change _).mpr ?_, g, (T.fixed g).mpr hg, ?_⟩
    · simpa [mul_assoc] using ha
    · rw [e]; group
  · rintro ⟨a, ha, g, hg, e⟩
    refine ⟨_, (T.change a).mp ha, g, (T.fixed g).mp hg, ?_⟩
    calc
      _ = y.val * (y.val⁻¹ * z.val) := (mul_inv_cancel_left _ _).symm
      _ = _ := by rw [e]; group

private lemma mul_fixed (x g : G) (hg : g ∈ fixedGroup (absoluteGaloisGroup F) G) :
    x * g ∈ T.E.Y ↔ x ∈ T.E.Y := by
  apply forall_congr'
  intro σ
  rw [show boundary (absoluteGaloisGroup F) (x * g) σ = boundary (absoluteGaloisGroup F) x σ by
    rw [boundary, smul_mul', hg σ, boundary]; group]

private lemma member (z : D.Y) : T.Conjugate z ↔ T.dc z ∈ T.C.fibre := by
  let _ := T.L.action
  constructor
  · rintro ⟨g, hg, he⟩
    have hc : y.val⁻¹ * z.val * g ∈ T.C.i.range := by
      rw [T.L.centralizer, MulAction.mem_stabilizer_iff, mul_smul, ← he, smul_inv_smul]
    obtain ⟨x, hx⟩ := hc
    have h := (T.fixed g).mpr hg
    refine ⟨_, ⟨x, ?_, g⁻¹, (fixedGroup _ _).inv_mem h, by rw [hx, mul_inv_cancel_right]⟩, rfl⟩
    rw [hx, T.mul_fixed _ g h, ← T.translate, mul_inv_cancel_left]
    exact z.property
  · rintro ⟨_, ⟨x, _, g, hg, rfl⟩, e⟩
    obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.eq.mp e
    have hc := T.C.contains ha
    have hs := T.C.i.range.mul_mem hc (show T.C.i x ∈ T.C.i.range from ⟨x, rfl⟩)
    have hfix := MulAction.mem_stabilizer_iff.mp (T.L.centralizer ▸ T.C.i.range.inv_mem hs :
      (a * T.C.i x)⁻¹ ∈ MulAction.stabilizer G T.L.point)
    refine ⟨(g * b)⁻¹, (T.fixed _).mp ((fixedGroup _ _).inv_mem ((fixedGroup _ _).mul_mem hg hb)), ?_⟩
    rw [he, ← mul_assoc a, mul_assoc (a * _), mul_inv_rev, mul_smul, hfix]

private lemma covers (b : T.C.fibre) : ∃ z : D.Y, T.dc z = b.val := by
  obtain ⟨w, ⟨x, hx, g, hg, e⟩, hw⟩ := b.property
  have h : w ∈ T.E.Y := by rw [e, T.mul_fixed _ _ hg]; exact hx
  refine ⟨⟨y.val * w, (T.translate _).mpr h⟩, ?_⟩
  change DoubleCoset.mk _ _ (y.val⁻¹ * (y.val * w)) = _
  rwa [inv_mul_cancel_left]

end DescentConjugacy.Chart

theorem descentConjugacy : DescentConjugacyStatement := by
  intro hc hf F _ A H p hp Γ I G _ _ _ _ _ _ _ D y T
  refine ⟨T.translate, T.same, ?_⟩
  intro R S cl c hi hcover hcl
  let f : {z // cl z = c} → T.C.fibre := fun z =>
    ⟨T.dc z.val.val, (T.member _).mp ((hcl z.val).mp z.property)⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b e
      exact Subtype.ext (Subtype.ext (hi a.val.property b.val.property
        ((T.same _ _).mpr (congrArg Subtype.val e))))
    · intro b
      obtain ⟨z, hz⟩ := T.covers b
      have hz' := (T.member z).mpr (hz.symm ▸ b.property : T.dc z ∈ T.C.fibre)
      obtain ⟨x, hx, ex⟩ := hcover z hz'
      have e := ((T.same x z).mp ex).trans hz
      have hm : T.dc x ∈ T.C.fibre := e.symm ▸ b.property
      exact ⟨⟨⟨x, hx⟩, (hcl _).mpr ((T.member x).mpr hm)⟩, Subtype.ext e⟩
  let e := Equiv.ofBijective f hb
  refine ⟨⟨e, fun _ => rfl⟩, ?_⟩
  rw [Nat.card_congr e]
  exact (hf hc H p hp T.C T.L).2.2

end Langlands.Stabilization.Descent
