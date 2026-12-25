import Langlands.Endoscopy.Cover.PinningCorrection
import Langlands.Topology.ComplexCharacterExtension

/-! # Proof of the simple root correction formula -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open Multiplicative Parameter TransferFactor

theorem simpleValues_surjective {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (b : P.Base) : Function.Surjective (simpleValues P b) := by
  intro e
  let f := Finsupp.linearCombination ℤ (fun i : b.support => P.coroot i)
  let g := Finsupp.linearCombination ℤ (fun i : b.support => Additive.ofMul (e i))
  have hf : Function.Injective f := b.linearIndepOn_coroot
  have hfm : Function.Injective f.toAddMonoidHom.toMultiplicative :=
    ofAdd.injective.comp (hf.comp toAdd.injective)
  obtain ⟨x, hx⟩ := Topology.exists_complex_character_extension
    f.toAddMonoidHom.toMultiplicative hfm g.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨x, ?_⟩
  funext i
  have h := DFunLike.congr_fun hx (ofAdd (Finsupp.single i 1))
  change x (ofAdd (f (Finsupp.single i 1))) = (g (Finsupp.single i 1)).toMul at h
  simp only [f, g, Finsupp.linearCombination_single, one_smul] at h
  exact h

private lemma conj_product {G : Type*} [Group G] (a b y : G) :
    a * (b * y * b⁻¹) * a⁻¹ = a * b * y * (a * b)⁻¹ := by
  rw [mul_inv_rev]
  simp only [mul_assoc]

private lemma correct_iff {G : Type*} [Group G] (a b y v : G) :
    a⁻¹ * b * y * (a⁻¹ * b)⁻¹ = v ↔ b * y * b⁻¹ = a * v * a⁻¹ := by
  rw [← conj_product, inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]

private lemma sign_change (d e a : ℂˣ) (hd : d ^ 2 = 1) (he : e ^ 2 = 1) (r : ℂ) :
    (a : ℂ) * (e * r) = (d : ℂ) * ((↑(d * e⁻¹ * a) : ℂ) * r) := by
  have hd' : (d : ℂ) * d = 1 := by
    simpa only [pow_two, Units.val_mul, Units.val_one] using congrArg Units.val hd
  rw [inv_eq_of_mul_eq_one_right (show e * e = 1 by rwa [← pow_two])]
  simp only [Units.val_mul]
  calc
    _ = ((d : ℂ) * d) * ((a : ℂ) * (e * r)) := by rw [hd', one_mul]
    _ = _ := by ac_rfl

theorem pinningCorrection : PinningCorrectionStatement := by
  intro W _ n grp ι X Y _ _ P b j u π m U hroot hinj hsign
  choose ε he hm using hsign
  have hi (i : b.support) : Function.Injective (U i) :=
    (hinj i i.property).comp ofAdd.injective
  have hj (x : Multiplicative Y →* ℂˣ) (i : b.support) (r : ℂ) :
      j x * U i r * (j x)⁻¹ = U i ((simpleValues P b x i : ℂ) * r) :=
    (hroot i i.property).2 x (ofAdd r)
  refine ⟨ε, he, hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε' hm'
    funext σ i
    apply Units.ext
    simpa only [mul_one] using hi i ((hm' σ i 1).symm.trans (hm σ i 1))
  · exact Classical.skolem.mp (fun σ => simpleValues_surjective P b (ε σ))
  · intro x
    constructor
    · intro hc σ
      funext i
      have h := hc σ i 1
      rw [correct_iff, hm, hj] at h
      apply Units.ext
      simpa using (hi i h).symm
    · intro hx σ i r
      rw [correct_iff, hm, hj, hx]
      simp
  · intro σ τ z h i
    have hp : (π (σ * τ))⁻¹ i = (π τ)⁻¹ ((π σ)⁻¹ i) := by
      rw [map_mul, mul_inv_rev]
      rfl
    have hc := conj_product (m σ) (m τ) (U ((π (σ * τ))⁻¹ i) 1)
    rw [h, ← conj_product (j z), hm, hj, hp, hm, hm] at hc
    apply eq_mul_inv_iff_mul_eq.mpr
    apply Units.ext
    simpa only [Units.val_mul, mul_one] using (hi i hc).symm
  · intro d hd
    refine ⟨fun σ i => d i * (d ((π σ)⁻¹ i))⁻¹ * ε σ i, ?_, ?_, fun _ _ => rfl⟩
    · intro σ i r
      unfold scaleRoots
      rw [hm, sign_change _ _ _ (hd i) (hd ((π σ)⁻¹ i))]
    · intro σ i
      rw [mul_pow, mul_pow, inv_pow, hd, hd, he, inv_one, one_mul, one_mul]

end Langlands.Endoscopy.Cover
