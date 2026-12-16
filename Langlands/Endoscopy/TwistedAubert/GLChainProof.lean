import Langlands.Endoscopy.TwistedAubert.GLChain
import Langlands.Endoscopy.TwistedAubert.ReversalSigns
import Langlands.Endoscopy.TwistedAubert.AssemblyProof
import Langlands.Representation.Aubert.GeneralLinearModulusCompatibilityProof
import Langlands.Representation.Classification.ParabolicConeSubgroupProof

/-! # Twisted transport on the normalized GL cut complex -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TwistedAubert

open Aubert Aubert.ActualCutComplex Aubert.Twisted Aubert.General.GroupTransport
open GeneralLinear Geometric

universe uF uE uV
variable {n : ℕ}

private theorem reflect_reflect (s : Cuts n) : reflect (reflect s) = s := by
  have h : (roots n).toEmbedding.trans (roots n).toEmbedding = Function.Embedding.refl _ := by
    ext i : 1
    exact Fin.rev_rev i
  rw [reflect, reflect, Finset.map_map, h, Finset.map_refl]

/-- On reversing positions and cuts, the two sides of each cut are exchanged. -/
private theorem block_rev_eq (s : Cuts n) (i j : Fin n) :
    blockIndex (shape (reflect s)) i.rev = blockIndex (shape (reflect s)) j.rev ↔
      blockIndex (shape s) i = blockIndex (shape s) j := by
  rw [blockIndex_eq_iff_cut_sides, blockIndex_eq_iff_cut_sides]
  simp only [shape, BlockShape.cuts_cutEquiv_symm, reflect, Finset.forall_mem_map]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  change (i.rev.val ≤ a.rev.val ↔ j.rev.val ≤ a.rev.val) ↔ (i.val ≤ a.val ↔ j.val ≤ a.val)
  simp only [Fin.val_rev]
  omega

private theorem block_rev_lt (s : Cuts n) {i j : Fin n}
    (h : blockIndex (shape s) i < blockIndex (shape s) j) :
    blockIndex (shape (reflect s)) j.rev < blockIndex (shape (reflect s)) i.rev := by
  have hij : i < j := lt_of_not_ge fun hji => h.not_ge (blockIndex_monotone _ hji)
  exact lt_of_le_of_ne (blockIndex_monotone _ (Fin.rev_le_rev.mpr hij.le))
    (mt (block_rev_eq s j i).mp h.ne')

section Matrices
open BaseChange Shimura.KottwitzDual

variable {F : Type uF} [Field F] {K : Type uE} [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (hσ : σ * σ = 1)

private theorem twist_entry (g : GeneralLinear n K) (i j : Fin n) :
    glTwist σ n hσ g i j = (-1 : K) ^ i.val * σ (g⁻¹ j.rev i.rev) * (-1 : K) ^ j.val := by
  rw [glTwist_apply]
  change (signedAntidiagonal n K * (inverseTranspose n K (entrywiseAut σ n g)).val *
    (signedAntidiagonal n K).transpose) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp only [Matrix.transpose_apply, signedAntidiagonal, ↓reduceIte,
        inverseTranspose_entry, ← map_inv, entrywiseAut_apply_apply]
    · intro a _ ha
      simp [signedAntidiagonal, ha]
    · simp
  · intro a _ ha
    simp [signedAntidiagonal, ha]
  · simp

private theorem twist_zero (g : GeneralLinear n K) (i j : Fin n)
    (h : g⁻¹ j.rev i.rev = 0) : glTwist σ n hσ g i j = 0 := by
  rw [twist_entry, h, map_zero, mul_zero, zero_mul]

private theorem twist_membership (H : Cuts n → Subgroup (GeneralLinear n K))
    (h : ∀ s g, g ∈ H (reflect s) → glTwist σ n hσ g ∈ H s) (s : Cuts n)
    (g : GeneralLinear n K) : g ∈ H (reflect s) ↔ glTwist σ n hσ g ∈ H s := by
  refine ⟨h s g, fun hg => ?_⟩
  have hh := h (reflect s) _ (by rw [reflect_reflect]; exact hg)
  rwa [glTwist_glTwist] at hh

private theorem twist_parabolic (s : Cuts n) (g : GeneralLinear n K) :
    g ∈ (shape (reflect s)).parabolic K ↔ glTwist σ n hσ g ∈ (shape s).parabolic K := by
  refine twist_membership σ hσ (fun t => (shape t).parabolic K) ?_ s g
  intro t b hb
  have hi := ((shape (reflect t)).parabolic K).inv_mem hb
  apply (mem_parabolic_iff_blockIndex K _ _).mpr
  intro i j h
  exact twist_zero σ hσ b i j ((mem_parabolic_iff_blockIndex K _ _).mp hi _ _ (block_rev_lt t h))

private theorem twist_levi (s : Cuts n) (g : GeneralLinear n K) :
    g ∈ (shape (reflect s)).leviSubgroup K ↔ glTwist σ n hσ g ∈ (shape s).leviSubgroup K := by
  refine twist_membership σ hσ (fun t => (shape t).leviSubgroup K) ?_ s g
  intro t b hb
  have hi := ((shape (reflect t)).leviSubgroup K).inv_mem hb
  apply (mem_leviSubgroup_iff_blockIndex _ K _).mpr
  intro i j h
  exact twist_zero σ hσ b i j ((mem_leviSubgroup_iff_blockIndex _ K _).mp hi _ _
    (mt (block_rev_eq t j i).mp (Ne.symm h)))

private theorem twist_radical (s : Cuts n) (g : GeneralLinear n K) :
    g ∈ (shape (reflect s)).unipotentSubgroup K ↔
      glTwist σ n hσ g ∈ (shape s).unipotentSubgroup K := by
  refine twist_membership σ hσ (fun t => (shape t).unipotentSubgroup K) ?_ s g
  intro t b hb
  have hi := ((shape (reflect t)).unipotentSubgroup K).inv_mem hb
  apply (mem_unipotentSubgroup_iff_blockIndex _ _).mpr
  intro i j h
  have hr : blockIndex (shape (reflect t)) i.rev ≤ blockIndex (shape (reflect t)) j.rev := by
    rcases h.lt_or_eq with hlt | he
    · exact (block_rev_lt t hlt).le
    · exact ((block_rev_eq t i j).mpr he.symm).le
  rw [twist_entry, (mem_unipotentSubgroup_iff_blockIndex _ _).mp hi _ _ hr]
  by_cases hij : i = j
  · subst j
    simp [← pow_add, ← two_mul, pow_mul]
  · have hji : j.rev ≠ i.rev := fun e => hij (Fin.rev_injective e).symm
    simp [hij, hji]

end Matrices

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{uE} p} (D : E.TopologicalData)

private theorem matching {F : Type uF} [Field F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1) (n : ℕ) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    ∀ hc : Continuous σ, Matches D (glTwistContinuous σ n hσ hc) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearNonarchimedean n
  intro hc
  refine ⟨twist_parabolic σ hσ, twist_levi σ hσ, twist_radical σ hσ, ?_⟩
  intro s b
  have ht := closedHalfCharacter_transport (glTwistContinuous σ n hσ hc)
    (twist_radical σ hσ s) (twist_parabolic σ hσ s)
    ((shape s).isClosed_unipotentSubgroup E.Carrier)
    ((shape (reflect s)).isClosed_unipotentSubgroup E.Carrier)
    (shape s).generalSemidirectDecomposition.le_normalizer
    (shape (reflect s)).generalSemidirectDecomposition.le_normalizer b
  have eq (B : BlockShape n) := B.generalHalfCharacter_eq (D.leviModulus B)
    (D.isOpen_ker_leviModulus B) (Parabolic.generalLinearModulusCompatibility E D B)
  rw [eq, eq] at ht
  exact ht.symm

variable (θ : letI := D.topology; GeneralLinear n E.Carrier ≃ₜ* GeneralLinear n E.Carrier)
  (A : letI := D.topology; SmoothRep.{0,uE,uV} ℂ (GeneralLinear n E.Carrier))
  (T : A ≃ₗ[ℂ] A)
  (hT : ∀ (g : GeneralLinear n E.Carrier) (v : A), T (action D A g v) = action D A (θ g) (T v))
  (m : Matches D θ)

private theorem coefficient_mk (s : Cuts n) (v : A) :
    coefficient D θ A T hT m s ((shape (reflect s)).jacquetMk (action D A) v) =
      (shape s).jacquetMk (action D A) (T v) := rfl

private theorem half_smul_inflated (s : Cuts n) (b : (shape s).parabolic E.Carrier) (v : A) :
    (D.parabolicHalfModulus (shape s) b : ℂ) •
      inflated D A s b ((shape s).jacquetMk (action D A) v) =
        (shape s).jacquetMk (action D A) (action D A b v) :=
  Transition.inducing_mk D (shape s) (action D A) b v

/-- Cancel the common induction half after intertwining the combined actions. -/
private theorem compatible : Compatible D θ A T hT m := by
  let := D.topology
  intro s b x
  obtain ⟨v, rfl⟩ := (shape (reflect s)).jacquetMk_surjective (action D A) x
  apply smul_right_injective _ (Units.ne_zero (D.parabolicHalfModulus (shape (reflect s)) b))
  dsimp only
  rw [← map_smul, half_smul_inflated, coefficient_mk, coefficient_mk, ← m.half s b,
    half_smul_inflated, subgroupEquiv_apply, hT]

variable (c : Compatible D θ A T hT m)

private theorem squares : Squares D θ A T hT m c := by
  let := D.topology
  refine ⟨coefficient_mk D θ A T hT m, fun _ _ _ => rfl, ?_⟩
  intro s t h
  let hr : reflect s ⊆ reflect t := Finset.map_subset_map.mpr h
  have hq (x : (shape (reflect s)).JacquetModule (action D A)) :
      coefficient D θ A T hT m t (Transition.quotient (action D A)
        (unipotentSubgroup_le_of_cuts_subset (by simpa using hr)) x) =
      Transition.quotient (action D A) (unipotentSubgroup_le_of_cuts_subset (by simpa using h))
        (coefficient D θ A T hT m s x) := by
    obtain ⟨v, rfl⟩ := (shape (reflect s)).jacquetMk_surjective (action D A) x
    rw [Transition.quotient_mk, coefficient_mk, coefficient_mk, Transition.quotient_mk]
  refine ⟨hq, fun f => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact hq (Induction.eval _ _ f (θ.symm g))

private theorem unsigned_intertwines (s : Cuts n) (g : GeneralLinear n E.Carrier)
    (f : Term D (action D A) (reflect s)) :
    unsigned D θ A T hT m c s (Transition.term D (shape (reflect s)) (action D A) g f) =
      Transition.term D (shape s) (action D A) (θ g) (unsigned D θ A T hT m c s f) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  exact Representation.IntertwiningMap.isIntertwining _ _
    (change D θ A T hT m c s).pullback.toIntertwiningMap g f

private theorem signed_intertwines (k : ℕ) (x : (diagram D (action D A)).Degree k)
    (g : GeneralLinear n E.Carrier) :
    signed D θ A T hT m c k (degreeRepresentation D (action D A) k g x) =
      degreeRepresentation D (action D A) k (θ g) (signed D θ A T hT m c k x) := by
  funext s
  let t : {s : Cuts n // s.card = k} := ⟨reflect s.1, (Finset.card_map _).trans s.2⟩
  change orientationSign (roots n) (reflect s.1) • unsigned D θ A T hT m c s.1
      (Transition.term D (shape (reflect s.1)) (action D A) g (x t)) =
    Transition.term D (shape s.1) (action D A) (θ g)
      (orientationSign (roots n) (reflect s.1) • unsigned D θ A T hT m c s.1 (x t))
  exact (congrArg (fun y : Term D (action D A) s.1 => orientationSign (roots n) t.1 • y)
    (unsigned_intertwines D θ A T hT m c s.1 g (x t))).trans
      ((Transition.term D (shape s.1) (action D A) (θ g)).map_smul _ _).symm

/-- Keep the source index explicit so this formula also applies on the return trip. -/
private theorem signed_eval_mk (k : ℕ) (x : (diagram D (action D A)).Degree k)
    (s t : {s : Cuts n // s.card = k}) (hst : reflect s.1 = t.1) (g : GeneralLinear n E.Carrier)
    (v : A) (z : ℂ) :
    letI := D.topology
    Induction.eval _ _ (x t) (θ.symm g) = z • (shape t.1).jacquetMk (action D A) v →
    Induction.eval _ _ (signed D θ A T hT m c k x s) g =
      (orientationSign (roots n) t.1 * z) • (shape s.1).jacquetMk (action D A) (T v) := by
  let := D.topology
  rcases t with ⟨t, ht⟩
  change reflect s.1 = t at hst
  subst t
  intro hv
  change orientationSign (roots n) (reflect s.1) • coefficient D θ A T hT m s.1
      (Induction.eval _ _ (x ⟨reflect s.1, ht⟩) (θ.symm g)) = _
  rw [hv, map_smul, coefficient_mk, smul_smul]

private theorem signed_square_eval (hθ : letI := D.topology; Function.Involutive θ.symm)
    (k : ℕ) (x : (diagram D (action D A)).Degree k)
    (s : {s : Cuts n // s.card = k}) (g : GeneralLinear n E.Carrier) (v : A) :
    letI := D.topology
    Induction.eval _ _ (x s) g = (shape s.1).jacquetMk (action D A) v →
    Induction.eval _ _ (signed D θ A T hT m c k (signed D θ A T hT m c k x) s) g =
      (shape s.1).jacquetMk (action D A) (T (T v)) := by
  let := D.topology
  intro hv
  let t : {s : Cuts n // s.card = k} := ⟨reflect s.1, (Finset.card_map _).trans s.2⟩
  have h₁ := signed_eval_mk D θ A T hT m c k x t s (reflect_reflect s.1) (θ.symm g) v 1
    (by rw [hθ g, one_smul]; exact hv)
  have h₂ := signed_eval_mk D θ A T hT m c k (signed D θ A T hT m c k x) s t rfl g (T v) _ h₁
  have ho : orientationSign (roots n) t.1 * orientationSign (roots n) s.1 = 1 :=
    orientationSign_square (roots n) (fun i => Fin.rev_rev i) s.1
  rw [mul_one, ho, one_smul] at h₂
  exact h₂

private theorem actionLaws (hθ : letI := D.topology; Function.Involutive θ.symm)
    (sq : Squares D θ A T hT m c) :
    ActionLaws D θ A T hT m c := by
  let := D.topology
  intro k x
  have hs := signed_square_eval D θ A T hT m c hθ k x
  refine ⟨signed_intertwines D θ A T hT m c k x, ?_, hs, ?_⟩
  · exact assembly n (diagram D (action D A)) (unsigned D θ A T hT m c)
      (fun s t h => (sq.2.2 s t h).2) k x
  · intro hTT
    funext s
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨v, hv⟩ := (shape s.1).jacquetMk_surjective (action D A) (Induction.eval _ _ (x s) g)
    exact (hs s g v hv.symm).trans ((congrArg ((shape s.1).jacquetMk (action D A)) (hTT v)).trans hv)

/-- The pinned involution acts on the normalized GL cut complex, with the
source orientation sign and square induced on values by the square of `T`. -/
theorem glChain : GLChainStatement.{uF,uE,uV} := by
  refine ⟨reversalSigns, ?_⟩
  intro p hp E D F hF hFE σ hσ n
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  intro hc
  let θ := glTwistContinuous σ n hσ hc
  refine ⟨?_, matching D σ hσ n hc, ?_⟩
  · intro J
    rw [reflect, Finset.map_sdiff, Finset.map_univ_equiv]
    rfl
  · intro m A T hT
    refine ⟨compatible D θ A T hT m, ?_⟩
    intro c
    have sq := squares D θ A T hT m c
    exact ⟨sq, actionLaws D θ A T hT m c (glTwist_glTwist σ n hσ) sq⟩

end Langlands.Endoscopy.TwistedAubert
