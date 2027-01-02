import Langlands.Endoscopy.Cover.Levi.BaerCharacter
import Langlands.Endoscopy.Cover.Levi.BaerCoordinatesProof
import Langlands.Endoscopy.Cover.Levi.BaerProof
import Langlands.Endoscopy.Cover.AdmissibleCharacterProof
import Langlands.Endoscopy.Cover.DoubleCoverProof
import Langlands.Endoscopy.Cover.ParameterTorsor

/-! # Descent and factorization of genuine characters for a signed partition -/

noncomputable section
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v

namespace CoverDatum.BaerComparison

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
  {A : CoverDatum F K T I} {B : CoverDatum F K T J} {D : CoverDatum F K T R}
  {e : (I ⊕ J) ≃ R} {hA : A.IsDoubleCover} {hB : B.IsDoubleCover} {hD : D.IsDoubleCover}
  {c : A.BaerComparison B D e hA hB hD}

private theorem descent_iff (hc : c.Laws) (ρ : A.Pairs B →ₜ* ℂˣ) :
    A.GenuineOnPair B ρ ↔ ∃! θ : GenuineCharacter D.inl, ∀ x, θ.val (c.merge x) = ρ x := by
  have signs := hc.2.2.1
  constructor
  · intro hρ
    have hk : c.merge.ker ≤ ρ.toMonoidHom.ker := by
      intro x hx
      obtain ⟨a, rfl⟩ := (hc.2.2.2.2 x).mp hx
      have hd : A.pairSigns B a a = A.pairSigns B a 1 * A.pairSigns B 1 a := by
        apply Subtype.ext
        change (A.inl a, B.inl a) = (A.inl a * A.inl 1, B.inl 1 * B.inl a)
        exact Prod.ext ((congrArg A.inl (mul_one a).symm).trans (map_mul A.inl a 1))
          ((congrArg B.inl (one_mul a).symm).trans (map_mul B.inl 1 a))
      change ρ (A.pairSigns B a a) = 1
      rw [hd, map_mul, hρ.1, hρ.2, ← pow_two]
      exact a.property
    let f := c.merge.liftOfSurjective hc.1.surjective ⟨ρ.toMonoidHom, hk⟩
    have hf (x) : f (c.merge x) = ρ x := by simp [f]
    have cont : Continuous f := by
      apply hc.1.isQuotientMap.continuous_iff.mpr
      rw [show f ∘ c.merge = ρ from funext hf]
      exact ρ.continuous
    have gen (a) : f (D.inl a) = (a : ℂˣ) := by
      have ha := signs a 1
      rw [mul_one] at ha
      rw [← ha, hf, hρ.1]
    refine ⟨⟨⟨f, cont⟩, gen⟩, hf, fun θ hθ => Subtype.ext (ContinuousMonoidHom.ext fun y => ?_)⟩
    obtain ⟨x, rfl⟩ := hc.1.surjective y
    exact (hθ x).trans (hf x).symm
  · rintro ⟨θ, hθ, _⟩
    constructor
    · intro a
      rw [← hθ, signs, mul_one, θ.property]
      rfl
    · intro b
      rw [← hθ, signs, one_mul, θ.property]
      rfl

private theorem genuine_product (hc : c.Laws) (α : GenuineCharacter A.inl)
    (β : GenuineCharacter B.inl) : ∃! θ, c.IsProduct α β θ := by
  let p : A.Pairs B →ₜ* A.DoubleCover :=
    ⟨pullbackFst _ _, continuous_fst.comp continuous_subtype_val⟩
  let q : A.Pairs B →ₜ* B.DoubleCover :=
    ⟨pullbackSnd _ _, continuous_snd.comp continuous_subtype_val⟩
  apply (descent_iff hc (α.val.comp p * β.val.comp q)).mp
  constructor
  · intro a
    change α.val (A.inl a) * β.val (B.inl 1) = _
    rw [map_one, map_one, mul_one]
    exact α.property a
  · intro b
    change α.val (A.inl 1) * β.val (B.inl b) = _
    rw [map_one, map_one, one_mul]
    exact β.property b

variable {α : GenuineCharacter A.inl} {β : GenuineCharacter B.inl} {θ : GenuineCharacter D.inl}

private theorem twist_product (hc : c.Laws) (hp : c.IsProduct α β θ)
    (ξ ξB : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ) :
    c.IsProduct (A.twistGenuine hA α ξ) (B.twistGenuine hB β ξB) (D.twistGenuine hD θ (ξ * ξB)) := by
  intro x
  change θ.val (c.merge x) * (ξ (D.projection (c.merge x)) * ξB (D.projection (c.merge x))) =
    α.val x.val.1 * ξ (A.projection x.val.1) * (β.val x.val.2 * ξB (B.projection x.val.2))
  rw [hp, ← (hc.2.1 x).1, ← (hc.2.1 x).2, mul_mul_mul_comm]

private theorem cancel_product (hc : c.Laws) (hp : c.IsProduct α β θ)
    (ξ : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ) :
    c.IsProduct (A.twistGenuine hA α ξ) (B.twistGenuine hB β ξ⁻¹) θ := by
  have h := twist_product hc hp ξ ξ⁻¹
  rw [mul_inv_cancel] at h
  intro x
  exact (mul_one _).symm.trans (h x)

/-- The first projection to the torus is onto, so the first factor determines
its partner in a fixed product. -/
private theorem right_unique {β' : GenuineCharacter B.inl}
    (hp : c.IsProduct α β θ) (hp' : c.IsProduct α β' θ) : β = β' := by
  refine Subtype.ext (ContinuousMonoidHom.ext fun y => ?_)
  obtain ⟨x, hx⟩ := hA.2.2.2.2.2.1.isOpenQuotientMap.surjective (B.projection y)
  let p : A.Pairs B := ⟨(x, y), hx⟩
  exact mul_left_cancel ((hp p).symm.trans (hp' p))

private theorem ambiguity (hc : c.Laws) (hp : c.IsProduct α β θ)
    (α' : GenuineCharacter A.inl) (β' : GenuineCharacter B.inl) :
    c.IsProduct α' β' θ ↔ ∃! ξ, α' = A.twistGenuine hA α ξ ∧ β' = B.twistGenuine hB β ξ⁻¹ := by
  obtain ⟨E, hE⟩ := ParameterTorsor.characterEquiv hA.2.2.2.2.2.1 α
  have ht (ξ) : E ξ = A.twistGenuine hA α ξ :=
    Subtype.ext (ContinuousMonoidHom.ext (hE ξ))
  constructor
  · intro hp'
    obtain ⟨ξ, hξ⟩ := E.surjective α'
    have ha := hξ.symm.trans (ht ξ)
    rw [ha] at hp'
    refine ⟨ξ, ⟨ha, right_unique hp' (cancel_product hc hp ξ)⟩, ?_⟩
    exact fun ξB hξB => E.injective (((ht ξB).trans hξB.1.symm).trans hξ.symm)
  · rintro ⟨ξ, ⟨rfl, rfl⟩, _⟩
    exact cancel_product hc hp ξ

/-- Descent uses only the quotient, sign, and base identities of the comparison. -/
theorem descentLaws (hc : c.Laws) : c.DescentLaws where
  descent := descent_iff hc
  product := genuine_product hc
  twist := fun _ _ _ => twist_product hc
  cancel := fun _ _ _ => cancel_product hc
  ambiguity := fun _ _ _ => ambiguity hc

omit [TopologicalSpace F] in
/-- A signed equivariant inclusion identifies both stabilizers, so it preserves
all the field conditions on the data. -/
private theorem restrict_data (A : CoverDatum F K T I) (D : CoverDatum F K T R)
    (f : I → R) (hf : Function.Injective f) (act : ∀ σ i, D.act σ (f i) = f (A.act σ i))
    (neg : ∀ i, D.neg (f i) = f (A.neg i)) (χ : R → Kˣ → ℂˣ) :
    (D.IsChi χ → A.IsChi (χ ∘ f)) ∧ (D.IsZeta χ → A.IsZeta (χ ∘ f)) ∧
      (D.IsContinuous χ → A.IsContinuous (χ ∘ f)) := by
  have field (i) : D.fieldUnits (f i) = A.fieldUnits i := by
    ext x
    change (∀ σ, D.act σ (f i) = f i → σ (x : K) = x) ↔
      ∀ σ, A.act σ i = i → σ (x : K) = x
    simp only [act, hf.eq_iff]
  have pair (i) : D.pairUnits (f i) = A.pairUnits i := by
    ext x
    change (∀ σ, D.act σ (f i) = f i ∨ D.act σ (f i) = D.neg (f i) → σ (x : K) = x) ↔
      ∀ σ, A.act σ i = i ∨ A.act σ i = A.neg i → σ (x : K) = x
    simp only [act, neg, hf.eq_iff]
  have symm (i) : D.Symmetric (f i) ↔ A.Symmetric i := by
    simp only [AdmissibleSet.Symmetric, act, neg, hf.eq_iff]
  have norm (i x) : D.IsNorm (f i) x ↔ A.IsNorm i x := by
    simp only [IsNorm, field, act, neg, hf.eq_iff]
  have family (hχ : D.IsCharacterFamily χ) : A.IsCharacterFamily (χ ∘ f) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i x hx y hy
      exact hχ.map_mul (f i) x (by rwa [field]) y (by rwa [field])
    · intro σ i x hx
      simpa only [Function.comp_apply, act] using hχ.galois σ (f i) x (by rwa [field])
    · intro i x hx
      simpa only [Function.comp_apply, neg] using hχ.neg (f i) x (by rwa [field])
  refine ⟨fun h => ⟨family h.toIsCharacterFamily, ?_⟩,
    fun h => ⟨family h.toIsCharacterFamily, ?_⟩, fun h i => ?_⟩
  · intro i hi x hx
    simpa only [Function.comp_apply, norm] using
      h.quadratic (f i) ((symm i).mpr hi) x (by rwa [pair])
  · intro i hi x hx
    exact h.trivial (f i) ((symm i).mpr hi) x (by rwa [pair])
  · simpa only [Function.comp_apply, field] using h (f i)

private theorem chi_product (c : A.BaerComparison B D e hA hB hD)
    (sa : Function.Surjective A.present) (sb : Function.Surjective B.present)
    {χ : R → Kˣ → ℂˣ} (hχ : D.IsChi χ)
    (ha : A.HasChiCharacter (fun i => χ (e (.inl i))) α)
    (hb : B.HasChiCharacter (fun j => χ (e (.inr j))) β) (hd : D.HasChiCharacter χ θ) :
    c.IsProduct α β θ := by
  rintro ⟨⟨x, y⟩, h⟩
  obtain ⟨p, rfl⟩ := sa x
  obtain ⟨q, rfl⟩ := sb y
  obtain ⟨z, hj, hm⟩ := c.join p q h
  change θ.val (c.merge ⟨(A.present p, B.present q), h⟩) = α.val (A.present p) * β.val (B.present q)
  change c.merge ⟨(A.present p, B.present q), h⟩ = D.present z at hm
  rw [hm]
  change θ.val (D.toCover (z.1, D.sampleLift z.2)) =
    α.val (A.toCover (p.1, A.sampleLift p.2)) * β.val (B.toCover (q.1, B.sampleLift q.2))
  rw [hd, ha, hb]
  simp only [hj.1, Subgroup.coe_mul, (c.products p q z hj).2 χ hχ.toIsCharacterFamily]
  exact mul_mul_mul_comm _ _ _ _

private theorem zeta_product (c : A.BaerComparison B D e hA hB hD)
    (sa : Function.Surjective A.present) (sb : Function.Surjective B.present)
    {ζ : R → Kˣ → ℂˣ} (hζ : D.IsZeta ζ) {ξ ξB ν : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ}
    (ha : A.HasZetaCharacter (fun i => ζ (e (.inl i))) ξ)
    (hb : B.HasZetaCharacter (fun j => ζ (e (.inr j))) ξB) (hd : D.HasZetaCharacter ζ ν) :
    ν = ξ * ξB := by
  apply ContinuousMonoidHom.ext
  intro t
  obtain ⟨x, hx⟩ := hA.2.2.2.2.2.1.isOpenQuotientMap.surjective t
  obtain ⟨y, hy⟩ := hB.2.2.2.2.2.1.isOpenQuotientMap.surjective t
  obtain ⟨p, rfl⟩ := sa x
  obtain ⟨q, rfl⟩ := sb y
  change p.2.val.1 = t at hx
  change q.2.val.1 = t at hy
  obtain ⟨z, hj, _⟩ := c.join p q (hx.trans hy.symm)
  have hz := hj.2.1.trans hx
  change ν t = ξ t * ξB t
  calc
    ν t = ν (D.forgetLift (D.sampleLift z.2)) := congrArg ν hz.symm
    _ = ξ (A.forgetLift (A.sampleLift p.2)) * ξB (B.forgetLift (B.sampleLift q.2)) := by
      rw [hd, ha, hb]
      exact (c.products p q z hj).2 ζ hζ.toIsCharacterFamily
    _ = ξ t * ξB t := congrArg₂ (· * ·) (congrArg ξ hx) (congrArg ξB hy)

/-- The product laws on data follow from the two tuple presentations, the
formulas for individual characters, and the comparison on joined tuples. -/
theorem dataLaws (c : A.BaerComparison B D e hA hB hD) (he : A.IsPartition B D e)
    (sa : Function.Surjective A.present) (sb : Function.Surjective B.present) : c.DataLaws := by
  have left := restrict_data A D (fun i => e (.inl i)) (e.injective.comp Sum.inl_injective)
    he.1 he.2.2.1
  have right := restrict_data B D (fun j => e (.inr j)) (e.injective.comp Sum.inr_injective)
    he.2.1 he.2.2.2.1
  have fa := characterFormulas hA.1
  have fb := characterFormulas hB.1
  have fd := characterFormulas hD.1
  refine ⟨⟨fa, fb, fd⟩, ?_, ?_, ?_⟩
  · intro χ hχ hc
    exact ⟨⟨(left χ).1 hχ, (left χ).2.2 hc⟩, ⟨(right χ).1 hχ, (right χ).2.2 hc⟩,
      fun _ _ _ => chi_product c sa sb hχ⟩
  · intro ζ hζ hc
    exact ⟨⟨(left ζ).2.1 hζ, (left ζ).2.2 hc⟩, ⟨(right ζ).2.1 hζ, (right ζ).2.2 hc⟩,
      fun _ _ _ => zeta_product c sa sb hζ⟩
  · intro χ χ' hχ hc hχ' hc' θ θ' ht ht'
    obtain ⟨hz, hzc⟩ := fd.2.2.1 χ χ' hχ hc hχ' hc'
    obtain ⟨ξ, hξ, _⟩ := fa.2.1 _ ((left _).2.1 hz) ((left _).2.2 hzc)
    obtain ⟨ξB, hξB, _⟩ := fb.2.1 _ ((right _).2.1 hz) ((right _).2.2 hzc)
    obtain ⟨ν, hν, _⟩ := fd.2.1 _ hz hzc
    have hprod := zeta_product c sa sb hz hξ hξB hν
    have hmul : D.HasChiCharacter (χ * (χ' / χ)) θ' := by rwa [mul_div_cancel]
    refine ⟨ξ, ξB, hξ, hξB, ?_⟩
    rw [← hprod]
    exact Subtype.ext (ContinuousMonoidHom.ext (character_twist ht hmul hν))

end CoverDatum.BaerComparison

/-- Genuine and ordinary character products for the disjoint union of signed sets. -/
theorem baerCharacter : BaerCharacterStatement.{u,r,s,v} := by
  intro F K _ _ _ _ _ _ T hT I J R _ _ _ A B D e he
  have sa := (baerCoordinates hT A).2.1.surjective
  have sb := (baerCoordinates hT B).2.1.surjective
  have laws (hA : A.IsDoubleCover) (hB : B.IsDoubleCover) (hD : D.IsDoubleCover)
      (c : A.BaerComparison B D e hA hB hD) (hc : c.Laws) : c.DescentLaws ∧ c.DataLaws :=
    ⟨CoverDatum.BaerComparison.descentLaws hc, c.dataLaws he sa sb⟩
  refine ⟨laws, ?_⟩
  intro _ hs
  have hA := doubleCover F K T hT hs I A
  have hB := doubleCover F K T hT hs J B
  have hD := doubleCover F K T hT hs R D
  obtain ⟨c, hc, _⟩ := baerDecomposition hT A B D e he hA hB hD
  exact ⟨hA, hB, hD, c, hc, laws hA hB hD c hc⟩

end Langlands.Endoscopy.Cover
