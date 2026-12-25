import Langlands.Stabilization.Local.Weighted.Expansions.LiftWeight
import Langlands.Stabilization.Local.Weighted.Expansions.CorootVolumeProof

/-! # Induction for the signed weight of an unordered root basis

Proof of `LiftWeightStatement`, following Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.3.10, pp. 297–298: the expansion of a
product of fibre sums as a sum over unordered lifts, the nonvanishing of
`d_R^G(M, L_β)` for the split space of each lift, and the signed weight identity
obtained from the projection of the orbit vectors. -/

noncomputable section
open Classical Langlands.GMFamily

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u
variable {I K : Type} {S B : Finset (K → ℤ)} {res : (K → ℤ) → I → ℤ} {A : Finset (I → ℤ)}

/-- A lift of `A` is a subset of `S` on which restriction is injective with image `A`. -/
lemma mem_rootLifts : B ∈ rootLifts S res A ↔ B ⊆ S ∧ Set.InjOn res B ∧ B.image res = A := by
  simp only [rootLifts, Finset.mem_filter, Finset.mem_powerset]

/-- The product over `A` of the sums over the fibres of restriction is the sum over
the unordered lifts of `A` of the products over the lift. -/
lemma prod_sum_lifts (S : Finset (K → ℤ)) (res : (K → ℤ) → I → ℤ) (A : Finset (I → ℤ))
    (x : (K → ℤ) → ℝ) : (∏ α ∈ A, ∑ β ∈ S with res β = α, x β) =
      ∑ B ∈ rootLifts S res A, ∏ β ∈ B, x β := by
  let F := fun α : A => S.filter (fun β => res β = α.val)
  let C := Fintype.piFinset F
  have hc (p : A → K → ℤ) : p ∈ C ↔ ∀ a, p a ∈ S ∧ res (p a) = a.val := by
    simp only [C, F, Fintype.mem_piFinset, Finset.mem_filter]
  have hi (p) (hp : p ∈ C) : Function.Injective p := by
    intro a b h
    exact Subtype.ext <| ((hc p).mp hp a).2.symm.trans
      ((congrArg res h).trans ((hc p).mp hp b).2)
  rw [← Finset.prod_coe_sort A, Finset.prod_univ_sum F (fun _ => x)]
  refine Finset.sum_bij (fun p _ => Finset.univ.image p) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (hc p).mp hp
    refine mem_rootLifts.mpr ⟨?_, ?_, ?_⟩
    · intro β hβ
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hβ
      exact (h a).1
    · intro β hβ γ hγ e
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hβ
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hγ
      rw [(h a).2, (h b).2] at e
      exact congrArg p (Subtype.ext e)
    · rw [Finset.image_image]
      have e : res ∘ p = Subtype.val := funext fun a => (h a).2
      rw [e]
      simp
  · intro p hp q hq he
    funext a
    have ha : p a ∈ Finset.univ.image q := he ▸ Finset.mem_image_of_mem p (Finset.mem_univ a)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ha
    have hba : b = a := Subtype.ext <| ((hc q).mp hq b).2.symm.trans
      ((congrArg res hb).trans ((hc p).mp hp a).2)
    exact hb.symm.trans (congrArg q hba)
  · intro B hB
    obtain ⟨hs, hj, he⟩ := mem_rootLifts.mp hB
    have h : ∀ a : A, ∃ β ∈ B, res β = a.val := fun a =>
      Finset.mem_image.mp (show a.val ∈ B.image res by rw [he]; exact a.property)
    choose p hp e using h
    refine ⟨p, (hc p).mpr fun a => ⟨hs (hp a), e a⟩, Finset.Subset.antisymm ?_ ?_⟩
    · exact Finset.image_subset_iff.mpr fun a _ => hp a
    · intro β hβ
      let a : A := ⟨res β, he ▸ Finset.mem_image_of_mem res hβ⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hj (hp a) hβ (e a)⟩
  · intro p hp
    exact (Finset.prod_image (hi p hp).injOn).symm

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {aG aR aM : Submodule ℝ E} {b : (K → ℤ) → E} {c : (I → ℤ) → E}

/-- For one lift `B`: `𝒜_G ⊆ 𝒜_{L_B}`, the descent coefficient `d_R^G(M, L_B)` is
nonzero, and the lower coroots form a basis of `𝒜_R ∩ 𝒜_{L_B}^⊥`, given that their
projections to `𝒜_M ∩ 𝒜_G^⊥` are positive multiples of the upper basis. -/
private lemma lift_geometry (hGM : aG ≤ aM) (hMR : aM ≤ aR)
    (hi : Set.InjOn res B) (he : B.image res = A)
    (hv : ∃ v : Module.Basis A ℝ (aM ⊓ aGᗮ : Submodule ℝ E), ∀ α, (v α : E) = c α)
    (hm : ∀ β ∈ B, b β ∈ aR ⊓ aGᗮ)
    (t : (K → ℤ) → ℝ) (ht : ∀ β ∈ B, 0 < t β ∧
      (aM ⊓ aGᗮ : Submodule ℝ E).starProjection (b β) = t β • c (res β)) :
    aG ≤ liftLevi aR b B ∧ descentD aG aR aM (liftLevi aR b B) ≠ 0 ∧
    ∃ v : Module.Basis B ℝ (aR ⊓ (liftLevi aR b B)ᗮ : Submodule ℝ E), ∀ β, (v β : E) = b β := by
  let U := (aM ⊓ aGᗮ : Submodule ℝ E)
  let L := liftLevi aR b B
  let V := (aR ⊓ Lᗮ : Submodule ℝ E)
  let W := Submodule.span ℝ (Set.range fun β : B => b β)
  have hw : W ≤ aR ⊓ aGᗮ := Submodule.span_le.mpr <| by
    rintro _ ⟨β, rfl⟩
    exact hm β β.property
  have hGL : aG ≤ L := le_inf (Submodule.le_orthogonal_iff_le_orthogonal.mpr
    (hw.trans inf_le_right)) (hGM.trans hMR)
  have hV : V = W := (inf_comm _ _).trans
    (Submodule.orthogonal_inf_orthogonal_inf_of_le (hw.trans inf_le_left))
  obtain ⟨v, hv⟩ := hv
  let e : B → A := fun β => ⟨res β, he ▸ Finset.mem_image_of_mem res β.property⟩
  have hinj : Function.Injective e := fun _ _ h => Subtype.ext <|
    hi (Subtype.property _) (Subtype.property _) (congrArg Subtype.val h)
  have hproj : LinearIndependent ℝ (fun β : B => U.starProjection (b β)) := by
    have h := ((v.linearIndependent.comp e hinj).map' U.subtype
      (LinearMap.ker_eq_bot.mpr U.subtype_injective)).units_smul
        (fun β => Units.mk0 (t β) (ht β β.property).1.ne')
    convert h using 1
    funext β
    change U.starProjection (b β) = t β • (v (e β) : E)
    rw [hv, (ht β β.property).2]
  have hl : LinearIndependent ℝ (fun β : B => b β) :=
    LinearIndependent.of_comp U.starProjection.toLinearMap hproj
  have hb : ∃ w : Module.Basis B ℝ V, ∀ β, (w β : E) = b β := by
    rw [hV]
    exact ⟨Module.Basis.span hl, Module.Basis.coe_span_apply hl⟩
  obtain ⟨w, hw⟩ := hb
  refine ⟨hGL, (dDescent_ne_zero_iff hGM hMR hGL).mpr ?_, w, hw⟩
  let f := descentProjection aM aG aR L
  have hf : Function.Injective f := by
    refine LinearMap.injective_of_linearIndependent w.span_eq ?_
    apply LinearIndependent.of_comp U.subtype
    change LinearIndependent ℝ (fun β => U.starProjection (w β : E))
    simp only [hw]
    exact hproj
  have hdim : Module.finrank ℝ V = Module.finrank ℝ U := by
    rw [Module.finrank_eq_card_basis w, Module.finrank_eq_card_basis v, Fintype.card_coe,
      Fintype.card_coe, ← he, Finset.card_image_of_injOn hi]
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf⟩

set_option maxHeartbeats 800000 in
/-- The lift expansion and the signed weight identity of II.3.10, pp. 297–298. -/
theorem liftWeight : LiftWeightStatement.{u} := by
  intro I K S res A
  refine ⟨prod_sum_lifts S res A, ?_⟩
  intro E _ _ _ aG aR aM χ ψ c ρ b τ U hGM hMR hu hv hd hρ
  let t := fun β => χ (res β) (b β)
  let x := fun β => χ (res β) (U.starProjection (τ β))
  have hx : basisWeight χ ρ A = rootVolume c A * ∑ B ∈ rootLifts S res A, ∏ β ∈ B, x β := by
    rw [basisWeight_coroot χ c ρ A (fun α ha => (hu α ha).1.1)
      (fun α ha => (hu α ha).2.2), ← prod_sum_lifts]
    refine congrArg (rootVolume c A * ·) (Finset.prod_congr rfl ?_)
    intro α ha
    rw [hρ α ha, map_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    simp only [x, (Finset.mem_filter.mp hβ).2]
  have hl : ∀ B ∈ rootLifts S res A, descentD aG aR aM (liftLevi aR b B) ≠ 0 ∧
      rootVolume c A * (∏ β ∈ B, x β) =
        descentD aG aR aM (liftLevi aR b B) * basisWeight ψ τ B := by
    intro B hB
    obtain ⟨hs, hi, he⟩ := mem_rootLifts.mp hB
    have ha (β) (hβ : β ∈ B) : res β ∈ A := he ▸ Finset.mem_image_of_mem res hβ
    have h₁ := fun β hβ => hu (res β) (ha β hβ)
    have h₂ := fun β hβ => hd β (hs hβ) (ha β hβ)
    have ht : ∀ β ∈ B, 0 < t β ∧ U.starProjection (b β) = t β • c (res β) :=
      fun β hβ => (h₁ β hβ).1.project (h₂ β hβ).1 (h₁ β hβ).2.1 (h₂ β hβ).2.2.1
    obtain ⟨hGL, hn, hw⟩ := lift_geometry hGM hMR hi he hv
      (fun β hβ => (h₂ β hβ).2.1) t ht
    refine ⟨hn, ?_⟩
    have hvol := (corootVolume E).2.2 I K res B χ ψ c b aG aR aM (liftLevi aR b B)
      hGM hMR hGL hn hi hw (fun β hβ => (h₁ β hβ).1) (fun β hβ => (h₂ β hβ).1)
      (fun β hβ => (h₁ β hβ).2.1) (fun β hβ => (h₂ β hβ).2.2.1)
    rw [he] at hvol
    have hprod : (∏ β ∈ B, x β) = (∏ β ∈ B, t β) * ∏ β ∈ B, ψ β (τ β) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun β hβ => ?_
      obtain ⟨s, hs⟩ := (h₂ β hβ).2.2.2
      simp only [x, hs, map_smul, (ht β hβ).2, (h₁ β hβ).1.1, (h₂ β hβ).1.1,
        smul_eq_mul, mul_one, one_mul, mul_comm]
    rw [hprod, ← mul_assoc, show rootVolume c A * (∏ β ∈ B, t β) = _ from hvol,
      basisWeight_coroot ψ b τ B (fun β hβ => (h₂ β hβ).1.1)
        (fun β hβ => (h₂ β hβ).2.2.2), mul_assoc]
  refine ⟨fun B hB => (hl B hB).1, ?_⟩
  rw [hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B hB => (hl B hB).2

end Langlands.Stabilization.Local.Weighted.Expansions
