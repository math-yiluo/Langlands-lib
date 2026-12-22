import Langlands.Endoscopy.TransferFactor.MWRoot

/-! # Comparison of the ordinary explicit MW and LS root factors -/

noncomputable section
namespace Langlands.Endoscopy.TransferFactor
open SimultaneousTransfer
universe u
variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]

/-- The weighted presentation of an MW term evaluates the same unit character
in all four cases. -/
lemma weightedTerm_mw (r : RootTerm F) : (weightedTerm r).mw r.norm.val = (r.value : ℂ) := by
  have h : (weightedTerm r).argument r.norm.val =
      SimultaneousTransfer.rootArgument r.typeTwo r.dualNorm r.norm r.a := by
    simp only [Weighted.RootFactor.argument, weightedTerm, Weighted.restrictedRootCase,
      SimultaneousTransfer.rootArgument]
    split_ifs <;> rfl
  unfold Weighted.RootFactor.mw
  rw [h]
  change chiValue r.χ _ = _
  rw [chiValue, dite_eq_right r.nonzero]
  rfl

lemma weightedTerm_prod (r : RootProduct F) :
    Weighted.mwDeltaII (fun o => weightedTerm (r.term o)) (fun o => (r.term o).norm.val) =
      (r.deltaII : ℂ) := by
  simp only [Weighted.mwDeltaII, weightedTerm_mw, RootProduct.deltaII, Units.coe_prod]

lemma weightedTerm_correction (r : RootTerm F) (h : r.typeTwo = false) :
    (weightedTerm r).correction = 1 := by
  by_cases hs : r.dualNorm = 1 <;>
    simp [weightedTerm, Weighted.RootFactor.correction, Weighted.restrictedRootCase, h, hs]

variable {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R RH : Finset X}
  {a : X → Kˣ} {χ : X → Kˣ → ℂˣ} {γ : Multiplicative X →* Kˣ} {α : X}

lemma chiValue_restrict (hχ : IsChiDatum ρ R χ) (hα : α ∈ R) (x : rootField ρ α) :
    chiValue (rootCharacter hχ hα) x = chiValue (χ α) (x : K) := by
  by_cases hx : x = 0
  · simp [chiValue, hx]
  have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  rw [chiValue, chiValue, dite_eq_right hx, dite_eq_right hx']
  change (χ α (Units.map ((rootField ρ α).val : rootField ρ α →* K) (Units.mk0 x hx)) : ℂ) = _
  congr 2

variable [IsGalois F K]

/-- On one ordinary orbit, MW gives the LS value off the endoscopic roots and
one on them. -/
lemma ordinaryTerm_value (hR : IsGaloisRootSet ρ R) (ha : IsADatum ρ R a)
    (hχ : IsChiDatum ρ R χ) (hγ : IsRationalPoint ρ γ) (s : X → ℂˣ)
    (hreg : ∀ β ∈ R, rootValue γ β ≠ 1) (hα : α ∈ R) :
    ((ordinaryTerm hR ha hχ hγ s hreg hα).value : ℂ) =
      if s α = 1 then 1 else chiValue (χ α) (rootArgument a γ α) := by
  let r := ordinaryTerm hR ha hχ hγ s hreg hα
  have h : (r.value : ℂ) = chiValue r.χ
      (SimultaneousTransfer.rootArgument r.typeTwo r.dualNorm r.norm r.a) := by
    rw [chiValue, dite_eq_right r.nonzero]
    rfl
  rw [h]
  change chiValue (rootCharacter hχ hα)
    (SimultaneousTransfer.rootArgument false (s α) (rootUnit _ (rootValue_mem hγ α))
      (rootUnit _ (rootDatum_mem ha hα))) = _
  by_cases hs : s α = 1
  · simp [SimultaneousTransfer.rootArgument, hs, chiValue]
  · simp only [SimultaneousTransfer.rootArgument, hs, Bool.false_eq_true, ↓reduceIte]
    rw [chiValue_restrict]
    rfl

open Classical in
lemma ordinaryProduct_deltaII (hR : IsGaloisRootSet ρ R)
    (hH : ∀ σ : K ≃ₐ[F] K, ∀ β ∈ RH, ρ σ β ∈ RH) (ha : IsADatum ρ R a)
    (hχ : IsChiDatum ρ R χ) (hγ : IsRationalPoint ρ γ) (s : X → ℂˣ)
    (hs : ∀ β ∈ R, s β = 1 ↔ β ∈ RH) (hreg : ∀ β ∈ R, rootValue γ β ≠ 1) :
    ((ordinaryProduct hR ha hχ hγ s hreg).deltaII : ℂ) = deltaII ρ R RH a χ γ := by
  have heq : orbits ρ (R \ RH) = (orbits ρ R).filter (fun O => s O.out ≠ 1) := by
    ext O
    rw [Finset.mem_filter]
    constructor
    · intro hO
      obtain ⟨β, hb, h⟩ := Finset.mem_image.mp hO
      obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hb
      have hm : O ∈ orbits ρ R := Finset.mem_image.mpr ⟨β, hb, h⟩
      refine ⟨hm, fun h1 => hn ?_⟩
      obtain ⟨σ, hσ⟩ : ∃ σ, ρ σ O.out = β := Quotient.exact (h.trans O.out_eq.symm)
      rw [← hσ]
      exact hH σ _ ((hs _ (out_mem_of_mem_orbits hR hm)).mp h1)
    · rintro ⟨hO, hsO⟩
      have h := out_mem_of_mem_orbits hR hO
      exact Finset.mem_image.mpr ⟨O.out, Finset.mem_sdiff.mpr
        ⟨h, fun h' => hsO ((hs _ h).mpr h')⟩, O.out_eq⟩
  unfold deltaII RootProduct.deltaII
  rw [Units.coe_prod, heq, Finset.prod_filter, Finset.prod_subtype (orbits ρ R)
    (p := fun O => O ∈ orbits ρ R) (fun _ => Iff.rfl)]
  refine Finset.prod_congr rfl fun O _ => ?_
  exact (ordinaryTerm_value hR ha hχ hγ s hreg (out_mem_of_mem_orbits hR O.property)).trans
    (by simp only [ite_not])

/-- Agreement of all three ordinary MW presentations with LS on actual tori. -/
theorem mwRootComparison : MWRootComparisonStatement.{u} := by
  intro F K _ _ _ _ T TH G H _ _ i j f hG hi hT γH a χ s ha hχ hs hreg
  let r := ordinaryProduct (rootFinset_isGaloisRootSet hG hi hT) ha hχ
    (isRationalPoint_pointValues F K T (pointImage f γH)) s hreg
  have hd : (r.deltaII : ℂ) = deltaIIOf K i j f a χ γH :=
    ordinaryProduct_deltaII _ (fun σ _ h =>
      rootFinsetFrom_galois (roots_baseChange_finite hG i hT) σ h) ha hχ _ s hs hreg
  have hw := (weightedTerm_prod r).trans hd
  have hc : Weighted.typeThreeCorrection (fun o => weightedTerm (r.term o)) = 1 :=
    Finset.prod_eq_one fun o _ => weightedTerm_correction (r.term o) rfl
  refine ⟨hd, hw, hc, ?_, hd ▸ r.deltaII.ne_zero⟩
  exact (Weighted.correctedDeltaII_eq _ _).trans (by rw [hc, div_one, hw])

end Langlands.Endoscopy.TransferFactor
