import Langlands.Endoscopy.LieKernel.RootNormChange

/-! # The Weil index product for a Galois-stable weight decomposition -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.Theta Langlands.Endoscopy.TransferFactor
open Classical

universe u v

namespace Langlands.Endoscopy.LieKernel.RootWeil

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X} {a a' : X → Kˣ}

abbrev symmOrbits (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) :=
  (orbits ρ R).filter (fun O => IsSymmetric ρ O.out)

private abbrev orb (ρ : Representation ℤ (K ≃ₐ[F] K) X) := Quotient.mk (orbitSetoid ρ)

private theorem orb_act (σ : K ≃ₐ[F] K) (i : X) : orb ρ (ρ σ i) = orb ρ i :=
  Quotient.sound ⟨σ, rfl⟩

private theorem root_act (hR : IsGaloisRootSet ρ R) (σ : K ≃ₐ[F] K) (i : X) :
    ρ σ i ∈ R ↔ i ∈ R := by
  refine ⟨fun hi => ?_, hR.galois_mem σ i⟩
  simpa only [ρ.inv_self_apply] using hR.galois_mem σ⁻¹ _ hi

private theorem root_neg (hR : IsGaloisRootSet ρ R) (i : X) : -i ∈ R ↔ i ∈ R := by
  refine ⟨fun hi => ?_, hR.neg_mem i⟩
  simpa only [neg_neg] using hR.neg_mem _ hi

private theorem mem_symm (hi : i ∈ R) : orb ρ i ∈ symmOrbits ρ R ↔ IsSymmetric ρ i := by
  have h : orb ρ i ∈ orbits ρ R := mem_orbits.mpr ⟨i, hi, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ) i
  rw [symmOrbits, Finset.mem_filter, and_iff_right h]
  exact hσ ▸ isSymmetric_galois_iff (ρ := ρ) σ i

/-- The zero part, the union of asymmetric orbits, and one part per symmetric orbit. -/
def part (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) (i : X) :
    Option (Option ↥(symmOrbits ρ R)) :=
  if i ∈ R then some (if h : orb ρ i ∈ symmOrbits ρ R then some ⟨orb ρ i, h⟩ else none)
  else none

private theorem part_act (hR : IsGaloisRootSet ρ R) (σ : K ≃ₐ[F] K) (i : X) :
    part ρ R (ρ σ i) = part ρ R i := by
  simp only [part, root_act hR, orb_act]

private theorem part_neg (hR : IsGaloisRootSet ρ R) (i : X) : part ρ R (-i) = part ρ R i := by
  by_cases hi : i ∈ R
  · by_cases h : IsSymmetric ρ i
    · have he : orb ρ (-i) = orb ρ i := Quotient.sound h
      simp only [part, root_neg hR, he]
    · have h1 := mt (mem_symm (ρ := ρ) hi).mp h
      have h2 := mt (mem_symm (ρ := ρ) (hR.neg_mem _ hi)).mp (mt (isSymmetric_neg_iff i).mp h)
      simp [part, h1, h2, root_neg hR]
  · simp [part, hi, root_neg hR]

private theorem part_some (hR : IsGaloisRootSet ρ R) (O : ↥(symmOrbits ρ R)) (i : X) :
    part ρ R i = some (some O) ↔ ∃ σ, ρ σ O.val.out = i := by
  have hO := out_mem_of_galois_stable hR.galois_mem (Finset.mem_filter.mp O.property).1
  constructor
  · unfold part
    split
    · split
      · intro he
        have h : orb ρ i = O.val := congrArg Subtype.val (Option.some.inj (Option.some.inj he))
        exact Quotient.exact (h.trans O.val.out_eq.symm)
      · simp
    · simp
  · rintro ⟨σ, rfl⟩
    have he : orb ρ (ρ σ O.val.out) = O.val := (orb_act σ _).trans O.val.out_eq
    have hm : orb ρ (ρ σ O.val.out) ∈ symmOrbits ρ R := he.symm ▸ O.property
    rw [part, ite_eq_left (hR.galois_mem σ _ hO), dite_eq_left hm]
    exact congrArg (fun o => some (some o)) (Subtype.ext he)

private theorem asymmetric_scale (hR : IsGaloisRootSet ρ R)
    (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a') :
    ∃ f : X → K, (∀ σ i, f (ρ σ i) = σ (f i)) ∧ (∀ i, f i ≠ 0) ∧
      ∀ i, part ρ R i = some none → i ∈ R ∧ f i * f (-i) = (↑(a' (-i) / a (-i)) : K) := by
  let f := fun i => if i ∈ R ∧ WellOrderingRel (orb ρ i) (orb ρ (-i)) then
    (↑(a' i / a i) : K) else 1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro σ i
    simp only [f, root_act hR, ← map_neg (ρ σ), orb_act]
    split
    · next h => exact congrArg Units.val (ha.div_galois ha' σ h.1)
    · exact (map_one σ).symm
  · intro i; unfold f; split
    · exact Units.ne_zero _
    · exact one_ne_zero
  · intro i hi
    have hr : i ∈ R := by by_contra h; simp [part, h] at hi
    have hn : orb ρ (-i) ≠ orb ρ i := by
      intro h
      have hm := (mem_symm (ρ := ρ) hr).mpr (Quotient.exact h)
      simp [part, hr, hm] at hi
    refine ⟨hr, ?_⟩
    simp only [f, hr, hR.neg_mem _ hr, true_and, neg_neg, ha.div_neg ha' hr]
    rcases trichotomous_of WellOrderingRel (orb ρ (-i)) (orb ρ i) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (asymm h), one_mul]
    · exact (hn h).elim
    · rw [ite_eq_left h, ite_eq_right (asymm h), mul_one]

namespace Splitting

variable [DecidableEq X] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [CharZero K] [IsGalois F K]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V] (D : Splitting V ρ R) {B C : LinearMap.BilinForm F V}

omit [CharZero K] in
/-- All asymmetric pairs together have unchanged Weil index. -/
theorem asymmetric_change (ψ : UnitaryAdditiveCharacter F) (τ : V ≃ₗ[F] V)
    (ho : D.Opposite B) (ht : ∀ x y, C x y = B x (τ y))
    (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a')
    (hd : ∀ i ∈ R, ∀ v, D.coord i (τ v) = (↑(a' i / a i) : K) • D.coord i v)
    (hs : (B.restrict (D.piece (fun i => part ρ R i = some none))).IsSymm)
    (hn : (B.restrict (D.piece (fun i => part ρ R i = some none))).Nondegenerate) :
    let U := D.piece (fun i => part ρ R i = some none)
    weilIndex (fun x : U => ψ.complex (C x x / 2)) =
      weilIndex (fun x : U => ψ.complex (B x x / 2)) := by
  let s := fun i => part ρ R i = some none
  obtain ⟨f, hg, hf, hm⟩ := asymmetric_scale D.stable ha ha'
  obtain ⟨e, he⟩ := D.scale s f hg (fun i _ => hf i)
  refine (WeilProof.weilIndex_halfPhase_linearEquiv ψ ψ (C.restrict (D.piece s)) hs hn e ?_).symm
  intro x
  change ψ.complex (B (e x) (e x) / 2) = ψ.complex (C x x / 2)
  rw [ht]
  congr 2
  apply (algebraMap F K).injective
  rw [D.pairing ho, D.pairing ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : s i
  · obtain ⟨hr, hmul⟩ := hm i hi
    rw [he, he, hd _ (D.stable.neg_mem _ hr), map_smul (B.baseChange K), LinearMap.smul_apply, map_smul,
      map_smul, ← mul_smul, hmul]
  · rw [x.property i hi, (e x).property i hi, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The two Cartan indices have modulus one. Their cross product with the two full
indices differs by the product of the symmetric orbit signs. -/
theorem change (ψ : UnitaryAdditiveCharacter F) (τ : V ≃ₗ[F] V)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (ho : D.Opposite B)
    (hs' : C.IsSymm) (hn' : C.Nondegenerate) (ho' : D.Opposite C)
    (ht : ∀ x y, C x y = B x (τ y)) (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a')
    (hd : ∀ i ∈ R, ∀ v, D.coord i (τ v) = (↑(a' i / a i) : K) • D.coord i v)
    (U : Submodule F V) (hU : ∀ v, v ∈ U ↔ ∀ i ∈ R, D.coord i v = 0) :
    let γ := fun (A : LinearMap.BilinForm F V) => weilIndex (fun x => ψ.complex (A x x / 2))
    let γ₀ := fun (A : LinearMap.BilinForm F V) => weilIndex (fun x : U => ψ.complex (A x x / 2))
    ‖γ₀ B‖ = 1 ∧ ‖γ₀ C‖ = 1 ∧ γ C * γ₀ B = γ B * γ₀ C *
      ∏ O ∈ symmOrbits ρ R, if IsRootNorm ρ O.out (a' O.out / a O.out) then (1 : ℂ) else -1 := by
  let S := symmOrbits ρ R
  let I := Option (Option ↥S)
  let W := fun j : I => D.piece (fun i => part ρ R i = j)
  have hW : DirectSum.IsInternal W := D.piece_internal _ (part_act D.stable)
  have h0 : U = W none := by
    ext v
    rw [hU]
    change _ ↔ ∀ i, ¬part ρ R i = none → D.coord i v = 0
    simp [part]
  have horth := D.piece_orthogonal ho _ (part_neg D.stable)
  have horth' := D.piece_orthogonal ho' _ (part_neg D.stable)
  have hnd := WeilOrthogonal.restrict_nondegenerate hs hn W hW.submodule_iSup_eq_top horth
  have hnd' := WeilOrthogonal.restrict_nondegenerate hs' hn' W hW.submodule_iSup_eq_top horth'
  have hsym (i) : (B.restrict (W i)).IsSymm := ⟨fun x y => hs.eq x y⟩
  have hsym' (i) : (C.restrict (W i)).IsSymm := ⟨fun x y => hs'.eq x y⟩
  let g := fun (A : LinearMap.BilinForm F V) (i : I) =>
    weilIndex (fun x : W i => ψ.complex (A x x / 2))
  let sign := fun O : Quotient (orbitSetoid ρ) =>
    if IsRootNorm ρ O.out (a' O.out / a O.out) then (1 : ℂ) else -1
  have hsk : g C (some none) = g B (some none) :=
    D.asymmetric_change ψ τ ho ht ha ha' hd (hsym _) (hnd _)
  have hsign : (∏ o : ↥S, g C (some (some o))) =
      (∏ O ∈ S, sign O) * ∏ o : ↥S, g B (some (some o)) := by
    rw [← Finset.prod_coe_sort S, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun o _ => ?_
    have hm := Finset.mem_filter.mp o.property
    exact D.symmetric_change ψ τ ho ht ha ha' hd
      (out_mem_of_galois_stable D.stable.galois_mem hm.1) hm.2 (part_some D.stable o)
      (hsym _) (hnd _) (hsym' _) (hnd' _)
  dsimp only
  rw [h0, WeilOrthogonal.weilIndex_halfPhase_eq_prod ψ hs hn W hW horth,
    WeilOrthogonal.weilIndex_halfPhase_eq_prod ψ hs' hn' W hW horth']
  have : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  have := IsModuleTopology.isTopologicalAddGroup F (W none)
  have := locallyCompactSpace_of_finiteDimensional F (W none)
  have := secondCountableTopology_of_finiteDimensional F (W none)
  have := compactOpenExhaustion_of_finiteDimensional F (W none)
  have := t2Space_of_finiteDimensional F (W none)
  refine ⟨norm_weilIndex (WeilProof.isCharacterOfSecondDegree_halfPhase ψ (hsym none) (hnd none)),
    norm_weilIndex (WeilProof.isCharacterOfSecondDegree_halfPhase ψ (hsym' none) (hnd' none)), ?_⟩
  change (∏ i, g C i) * g B none = (∏ i, g B i) * g C none * ∏ O ∈ S, sign O
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_option, Fintype.prod_option,
    hsk, hsign]
  ring

end Splitting
end Langlands.Endoscopy.LieKernel.RootWeil
