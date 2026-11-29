import Langlands.BushnellKutzko.CharacterIntertwining
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Group.Commutator

/-! # Propagation of characters through a Heisenberg pair

For a finite group `G`, subgroups `H ≤ J`, and a character `ϑ` of `H` that is invariant under
`J`, whose commutator form on `J` has radical `H`, and whose `G`-intertwining lies in `J`, every
representation containing `ϑ` contains every character `χ` of every subgroup `K` that agrees with
`ϑ` on `K ∩ H`. The proof is a computation in the group algebra `ℂ[G]`. -/

noncomputable section

open MonoidAlgebra
open scoped commutatorElement

namespace Langlands.BushnellKutzko

namespace CharacterPropagation

open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

/-- The idempotent `e_ϑ = |H|⁻¹ ∑_{h ∈ H} ϑ(h)⁻¹ h` of a character `ϑ` of a subgroup `H`. -/
def charIdem (H : Subgroup G) (ϑ : H →* ℂˣ) : MonoidAlgebra ℂ G :=
  ((Fintype.card H : ℂ)⁻¹) • ∑ h : H, MonoidAlgebra.single (h : G) ((ϑ h⁻¹ : ℂˣ) : ℂ)

variable (H : Subgroup G) (ϑ : H →* ℂˣ)

theorem card_ne_zero : (Fintype.card H : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem coeff_charIdem_apply (x : G) :
    (charIdem H ϑ).coeff x = ((Fintype.card H : ℂ)⁻¹) *
      ∑ h : H, if (h : G) = x then ((ϑ h⁻¹ : ℂˣ) : ℂ) else 0 := by
  unfold charIdem
  rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply', smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem coeff_charIdem_of_mem {x : G} (hx : x ∈ H) :
    (charIdem H ϑ).coeff x = ((Fintype.card H : ℂ)⁻¹) * ((ϑ (⟨x, hx⟩ : H)⁻¹ : ℂˣ) : ℂ) := by
  rw [coeff_charIdem_apply]
  congr 1
  rw [Finset.sum_eq_single (⟨x, hx⟩ : H)]
  · simp
  · intro h _ hne
    rw [ite_eq_right_iff]
    intro he
    exact absurd (Subtype.ext he) hne
  · simp

theorem coeff_charIdem_of_not_mem {x : G} (hx : x ∉ H) : (charIdem H ϑ).coeff x = 0 := by
  rw [coeff_charIdem_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro h _
  rw [ite_eq_right_iff]
  rintro rfl
  exact absurd h.2 hx

theorem single_mul_charIdem (h : H) :
    MonoidAlgebra.single (h : G) (1 : ℂ) * charIdem H ϑ = ((ϑ h : ℂˣ) : ℂ) • charIdem H ϑ := by
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  by_cases hx : x ∈ H
  · have hx' : (h : G)⁻¹ * x ∈ H := H.mul_mem (H.inv_mem h.2) hx
    rw [coeff_charIdem_of_mem H ϑ hx', coeff_charIdem_of_mem H ϑ hx]
    have he : (⟨(h : G)⁻¹ * x, hx'⟩ : H)⁻¹ = (⟨x, hx⟩ : H)⁻¹ * h := by
      apply Subtype.ext
      simp [mul_inv_rev]
    rw [he, map_mul, Units.val_mul]
    ring
  · have hx' : (h : G)⁻¹ * x ∉ H := by
      intro hm
      apply hx
      have := H.mul_mem h.2 hm
      simpa using this
    rw [coeff_charIdem_of_not_mem H ϑ hx', coeff_charIdem_of_not_mem H ϑ hx, mul_zero]

theorem charIdem_mul_single (h : H) :
    charIdem H ϑ * MonoidAlgebra.single (h : G) (1 : ℂ) = ((ϑ h : ℂˣ) : ℂ) • charIdem H ϑ := by
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  by_cases hx : x ∈ H
  · have hx' : x * (h : G)⁻¹ ∈ H := H.mul_mem hx (H.inv_mem h.2)
    rw [coeff_charIdem_of_mem H ϑ hx', coeff_charIdem_of_mem H ϑ hx]
    have he : (⟨x * (h : G)⁻¹, hx'⟩ : H)⁻¹ = h * (⟨x, hx⟩ : H)⁻¹ := by
      apply Subtype.ext
      simp [mul_inv_rev]
    rw [he, map_mul, Units.val_mul]
    ring
  · have hx' : x * (h : G)⁻¹ ∉ H := by
      intro hm
      apply hx
      have := H.mul_mem hm h.2
      simpa using this
    rw [coeff_charIdem_of_not_mem H ϑ hx', coeff_charIdem_of_not_mem H ϑ hx, mul_zero]

/-- An element normalizing `H` and fixing `ϑ` commutes with `e_ϑ`. -/
theorem single_mul_charIdem_comm (J : Subgroup G)
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h)
    {y : G} (hy : y ∈ J) :
    MonoidAlgebra.single y (1 : ℂ) * charIdem H ϑ = charIdem H ϑ * MonoidAlgebra.single y 1 := by
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_mul_single_apply,
    mul_one]
  by_cases hx : y⁻¹ * x ∈ H
  · obtain ⟨hm, he⟩ := hconj y hy ⟨_, hx⟩
    have hxy : x * y⁻¹ = y * (y⁻¹ * x) * y⁻¹ := by group
    have hm' : x * y⁻¹ ∈ H := hxy ▸ hm
    rw [coeff_charIdem_of_mem H ϑ hx, coeff_charIdem_of_mem H ϑ hm']
    have he' : (⟨x * y⁻¹, hm'⟩ : H) = ⟨_, hm⟩ := Subtype.ext hxy
    rw [he', map_inv, map_inv, he]
  · have hx' : x * y⁻¹ ∉ H := by
      intro hm
      obtain ⟨hm', -⟩ := hconj y⁻¹ (J.inv_mem hy) ⟨_, hm⟩
      apply hx
      have hxy : y⁻¹ * (x * y⁻¹) * y⁻¹⁻¹ = y⁻¹ * x := by group
      rw [← hxy]
      exact hm'
    rw [coeff_charIdem_of_not_mem H ϑ hx, coeff_charIdem_of_not_mem H ϑ hx']

/-- `e_ϑ g e_ϑ = 0` unless `g` intertwines `ϑ`. -/
theorem charIdem_mul_single_mul_charIdem_eq_zero {g : G}
    (hg : g ∉ characterSelfIntertwining ϑ) :
    charIdem H ϑ * MonoidAlgebra.single g (1 : ℂ) * charIdem H ϑ = 0 := by
  simp only [characterSelfIntertwining, characterIntertwining, Set.mem_ofPred_eq,
    not_forall] at hg
  obtain ⟨h, hh, hne⟩ := hg
  set X := charIdem H ϑ * MonoidAlgebra.single g (1 : ℂ) * charIdem H ϑ with hX
  have h1 : charIdem H ϑ * MonoidAlgebra.single (g * (h : G) * g⁻¹) (1 : ℂ) *
      MonoidAlgebra.single g 1 * charIdem H ϑ = ((ϑ ⟨_, hh⟩ : ℂˣ) : ℂ) • X := by
    have := charIdem_mul_single H ϑ ⟨_, hh⟩
    simp only at this
    rw [this, smul_mul_assoc, smul_mul_assoc]
  have h2 : charIdem H ϑ * MonoidAlgebra.single (g * (h : G) * g⁻¹) (1 : ℂ) *
      MonoidAlgebra.single g 1 * charIdem H ϑ = ((ϑ h : ℂˣ) : ℂ) • X := by
    have hs : MonoidAlgebra.single (g * (h : G) * g⁻¹) (1 : ℂ) * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * MonoidAlgebra.single (h : G) 1 := by
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
      congr 1; group
    rw [mul_assoc (charIdem H ϑ), hs, ← mul_assoc, mul_assoc _ _ (charIdem H ϑ),
      single_mul_charIdem, mul_smul_comm]
  have h3 : (((ϑ ⟨_, hh⟩ : ℂˣ) : ℂ) - ((ϑ h : ℂˣ) : ℂ)) • X = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact absurd (Units.val_injective (sub_eq_zero.mp h4)) hne
  · exact h4

/-- Elements of the group algebra supported on `J`. -/
def supportedOn (J : Subgroup G) : Submodule ℂ (MonoidAlgebra ℂ G) where
  carrier := {f | ∀ x ∉ J, f.coeff x = 0}
  add_mem' {f g} hf hg x hx := by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hf x hx, hg x hx, add_zero]
  zero_mem' x _ := rfl
  smul_mem' c f hf x hx := by
    rw [MonoidAlgebra.coeff_smul_apply, hf x hx, smul_zero]

variable {H ϑ}

omit [Fintype G] in
theorem single_mul_mem_supportedOn {J : Subgroup G} {g : G} (hg : g ∈ J) (r : ℂ)
    {f : MonoidAlgebra ℂ G} (hf : f ∈ supportedOn J) :
    MonoidAlgebra.single g r * f ∈ supportedOn J := by
  intro x hx
  rw [MonoidAlgebra.coeff_single_mul_apply, hf, mul_zero]
  intro hm
  apply hx
  have := J.mul_mem hg hm
  simpa using this

theorem charIdem_mul_mem_supportedOn {J : Subgroup G} (hHJ : H ≤ J)
    {f : MonoidAlgebra ℂ G} (hf : f ∈ supportedOn J) :
    charIdem H ϑ * f ∈ supportedOn J := by
  unfold charIdem
  rw [smul_mul_assoc, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun h _ => single_mul_mem_supportedOn (hHJ h.2) _ hf)

theorem charIdem_mem_supportedOn {J : Subgroup G} (hHJ : H ≤ J) :
    charIdem H ϑ ∈ supportedOn J := by
  intro x hx
  exact coeff_charIdem_of_not_mem H ϑ fun hm => hx (hHJ hm)

/-- `e_ϑ f e_ϑ` is supported on `J` when the intertwining of `ϑ` lies in `J`. -/
theorem charIdem_mul_mul_charIdem_mem_supportedOn {J : Subgroup G} (hHJ : H ≤ J)
    (hint : characterSelfIntertwining ϑ ⊆ (J : Set G)) (f : MonoidAlgebra ℂ G) :
    charIdem H ϑ * f * charIdem H ϑ ∈ supportedOn J := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
  | add f g hf hg => rw [mul_add, add_mul]; exact Submodule.add_mem _ hf hg
  | single g r =>
    have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [hs, mul_smul_comm, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    by_cases hg : g ∈ characterSelfIntertwining ϑ
    · rw [mul_assoc]
      exact charIdem_mul_mem_supportedOn hHJ
        (single_mul_mem_supportedOn (hint hg) 1 (charIdem_mem_supportedOn hHJ))
    · rw [charIdem_mul_single_mul_charIdem_eq_zero H ϑ hg]
      exact Submodule.zero_mem _

/-! ### The trace functional and idempotence -/

omit [Fintype G] in
/-- The coefficient at `1` is a trace: `(A B)(1) = (B A)(1)`. -/
theorem coeff_one_mul_comm (A B : MonoidAlgebra ℂ G) : (A * B).coeff 1 = (B * A).coeff 1 := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ =>
    rw [add_mul, mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, h₁, h₂]
  | single a r =>
    rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply, mul_one,
      one_mul, mul_comm]

variable (H ϑ)

theorem single_mul_charIdem' (h : H) (r : ℂ) :
    MonoidAlgebra.single (h : G) r * charIdem H ϑ = (r * ((ϑ h : ℂˣ) : ℂ)) • charIdem H ϑ := by
  have hs : MonoidAlgebra.single (h : G) r = r • MonoidAlgebra.single (h : G) (1 : ℂ) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [hs, smul_mul_assoc, single_mul_charIdem, smul_smul]

omit [Fintype G] in
theorem val_inv_mul_val (h : H) : ((ϑ h⁻¹ : ℂˣ) : ℂ) * ((ϑ h : ℂˣ) : ℂ) = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

theorem charIdem_mul_self : charIdem H ϑ * charIdem H ϑ = charIdem H ϑ := by
  have hE : charIdem H ϑ =
      ((Fintype.card H : ℂ)⁻¹) • ∑ h : H, MonoidAlgebra.single (h : G) ((ϑ h⁻¹ : ℂˣ) : ℂ) :=
    rfl
  nth_rw 1 [hE]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [single_mul_charIdem', val_inv_mul_val, one_smul, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (card_ne_zero H), one_smul]

/-! ### The averaged element -/

variable (K : Subgroup G) (χ : K →* ℂˣ) (J : Subgroup G)

/-- The conjugate `y⁻¹ e_χ y` of the idempotent of `χ`. -/
def conjIdem (y : G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.single y⁻¹ (1 : ℂ) * charIdem K χ * MonoidAlgebra.single y 1

/-- The element `z = ∑_{y ∈ J} e_ϑ (y⁻¹ e_χ y) e_ϑ`. -/
def avgElem : MonoidAlgebra ℂ G :=
  ∑ y : J, charIdem H ϑ * conjIdem K χ (y : G) * charIdem H ϑ

theorem avgElem_mul_single (h : H) :
    avgElem H ϑ K χ J * MonoidAlgebra.single (h : G) (1 : ℂ) =
      ((ϑ h : ℂˣ) : ℂ) • avgElem H ϑ K χ J := by
  rw [avgElem, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, charIdem_mul_single, mul_smul_comm]

theorem single_mul_avgElem (h : H) :
    MonoidAlgebra.single (h : G) (1 : ℂ) * avgElem H ϑ K χ J =
      ((ϑ h : ℂˣ) : ℂ) • avgElem H ϑ K χ J := by
  rw [avgElem, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← mul_assoc, single_mul_charIdem, smul_mul_assoc, smul_mul_assoc]

theorem single_mul_conjIdem (x y : G) :
    MonoidAlgebra.single y (1 : ℂ) * conjIdem K χ x =
      conjIdem K χ (x * y⁻¹) * MonoidAlgebra.single y 1 := by
  simp only [conjIdem, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
  rw [mul_assoc _ _ (MonoidAlgebra.single y (1 : ℂ)), MonoidAlgebra.single_mul_single, mul_one]
  congr 2 <;> group

variable {H ϑ J}

theorem single_mul_avgElem_comm
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h) (y : J) :
    MonoidAlgebra.single (y : G) (1 : ℂ) * avgElem H ϑ K χ J =
      avgElem H ϑ K χ J * MonoidAlgebra.single (y : G) 1 := by
  have hc := single_mul_charIdem_comm H ϑ J hconj y.2
  rw [avgElem, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ x : J, MonoidAlgebra.single (y : G) (1 : ℂ) *
      (charIdem H ϑ * conjIdem K χ (x : G) * charIdem H ϑ) =
      charIdem H ϑ * conjIdem K χ ((x * y⁻¹ : J) : G) * charIdem H ϑ *
        MonoidAlgebra.single (y : G) 1 := by
    intro x
    rw [← mul_assoc, ← mul_assoc, hc, mul_assoc (charIdem H ϑ), single_mul_conjIdem]
    simp only [mul_assoc, Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [hc]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ fun x => rfl

theorem avgElem_mem_supportedOn (hHJ : H ≤ J)
    (hint : characterSelfIntertwining ϑ ⊆ (J : Set G)) :
    avgElem H ϑ K χ J ∈ supportedOn J :=
  Submodule.sum_mem _ fun _ _ => charIdem_mul_mul_charIdem_mem_supportedOn hHJ hint _

theorem coeff_avgElem_mul_inv (h : H) (g : G) :
    (avgElem H ϑ K χ J).coeff (g * (h : G)⁻¹) = ((ϑ h : ℂˣ) : ℂ) * (avgElem H ϑ K χ J).coeff g := by
  have := congrArg (fun A => A.coeff g) (avgElem_mul_single H ϑ K χ J h)
  simpa only [MonoidAlgebra.coeff_mul_single_apply, mul_one, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul] using this

theorem coeff_avgElem_inv_mul (h : H) (g : G) :
    (avgElem H ϑ K χ J).coeff ((h : G)⁻¹ * g) = ((ϑ h : ℂˣ) : ℂ) * (avgElem H ϑ K χ J).coeff g := by
  have := congrArg (fun A => A.coeff g) (single_mul_avgElem H ϑ K χ J h)
  simpa only [MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul] using this

theorem coeff_avgElem_conj
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h) (y : J) (g : G) :
    (avgElem H ϑ K χ J).coeff ((y : G)⁻¹ * g) = (avgElem H ϑ K χ J).coeff (g * (y : G)⁻¹) := by
  have := congrArg (fun A => A.coeff g) (single_mul_avgElem_comm K χ hconj y)
  simpa only [MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_mul_single_apply,
    mul_one] using this

/-- The radical argument: `z` vanishes on `J \ H`. -/
theorem coeff_avgElem_eq_zero_of_not_mem
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h)
    (hrad : ∀ x ∈ J, x ∉ H → ∃ y ∈ J, ∃ hm : ⁅x, y⁆ ∈ H, ϑ ⟨_, hm⟩ ≠ 1)
    {x : G} (hxJ : x ∈ J) (hxH : x ∉ H) : (avgElem H ϑ K χ J).coeff x = 0 := by
  obtain ⟨y, hyJ, hm, hne⟩ := hrad x hxJ hxH
  have h1 := coeff_avgElem_conj K χ hconj ⟨y, hyJ⟩⁻¹ (x * y⁻¹)
  simp only [inv_inv, InvMemClass.coe_inv, inv_mul_cancel_right] at h1
  have hyx : y * (x * y⁻¹) = ((⟨_, hm⟩ : H) : G)⁻¹ * x := by
    simp only [commutatorElement_def]
    group
  rw [hyx, coeff_avgElem_inv_mul] at h1
  have h2 : (((ϑ ⟨_, hm⟩ : ℂˣ) : ℂ) - 1) * (avgElem H ϑ K χ J).coeff x = 0 := by
    rw [sub_mul, one_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h3)) hne
  · exact h3

theorem coeff_avgElem_of_mem {x : G} (hx : x ∈ H) :
    (avgElem H ϑ K χ J).coeff x =
      ((ϑ (⟨x, hx⟩ : H)⁻¹ : ℂˣ) : ℂ) * (avgElem H ϑ K χ J).coeff 1 := by
  have h1 := coeff_avgElem_mul_inv (ϑ := ϑ) K χ (J := J) ⟨x, hx⟩ x
  simp only [mul_inv_cancel] at h1
  rw [h1, ← mul_assoc, val_inv_mul_val, one_mul]

/-- `z` is the multiple `|H| z(1) e_ϑ` of the idempotent of `ϑ`. -/
theorem avgElem_eq_smul_charIdem (hHJ : H ≤ J)
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h)
    (hrad : ∀ x ∈ J, x ∉ H → ∃ y ∈ J, ∃ hm : ⁅x, y⁆ ∈ H, ϑ ⟨_, hm⟩ ≠ 1)
    (hint : characterSelfIntertwining ϑ ⊆ (J : Set G)) :
    avgElem H ϑ K χ J =
      ((Fintype.card H : ℂ) * (avgElem H ϑ K χ J).coeff 1) • charIdem H ϑ := by
  apply MonoidAlgebra.coeff_injective
  ext x
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hxH : x ∈ H
  · rw [coeff_avgElem_of_mem K χ hxH, coeff_charIdem_of_mem H ϑ hxH]
    have := card_ne_zero H
    field_simp
  · rw [coeff_charIdem_of_not_mem H ϑ hxH, mul_zero]
    by_cases hxJ : x ∈ J
    · exact coeff_avgElem_eq_zero_of_not_mem K χ hconj hrad hxJ hxH
    · exact avgElem_mem_supportedOn K χ hHJ hint x hxJ

/-- `z(1) = |J| (e_χ e_ϑ)(1)`. -/
theorem coeff_avgElem_one
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h) :
    (avgElem H ϑ K χ J).coeff 1 =
      (Fintype.card J : ℂ) * (charIdem K χ * charIdem H ϑ).coeff 1 := by
  rw [avgElem, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hterm : ∀ y : J, (charIdem H ϑ * conjIdem K χ (y : G) * charIdem H ϑ).coeff 1 =
      (charIdem K χ * charIdem H ϑ).coeff 1 := by
    intro y
    have hc := single_mul_charIdem_comm H ϑ J hconj y.2
    calc (charIdem H ϑ * conjIdem K χ (y : G) * charIdem H ϑ).coeff 1
        = (conjIdem K χ (y : G) * charIdem H ϑ * charIdem H ϑ).coeff 1 := by
          rw [mul_assoc, coeff_one_mul_comm]
      _ = (MonoidAlgebra.single (y : G)⁻¹ (1 : ℂ) * (charIdem K χ * charIdem H ϑ *
            MonoidAlgebra.single (y : G) 1)).coeff 1 := by
          rw [mul_assoc (conjIdem K χ (y : G)), charIdem_mul_self, conjIdem,
            mul_assoc _ (MonoidAlgebra.single (y : G) 1), hc]
          simp only [mul_assoc]
      _ = (charIdem K χ * charIdem H ϑ * MonoidAlgebra.single (y : G) 1 *
            MonoidAlgebra.single (y : G)⁻¹ (1 : ℂ)).coeff 1 := coeff_one_mul_comm _ _
      _ = (charIdem K χ * charIdem H ϑ).coeff 1 := by
          rw [mul_assoc _ (MonoidAlgebra.single (y : G) 1), MonoidAlgebra.single_mul_single,
            mul_inv_cancel, mul_one, ← MonoidAlgebra.one_def, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem coeff_charIdem_mul_charIdem_one
    (hχ : ∀ k : K, ∀ hk : (k : G) ∈ H, χ k = ϑ ⟨k, hk⟩) :
    (charIdem K χ * charIdem H ϑ).coeff 1 =
      (Fintype.card K : ℂ)⁻¹ * (((Finset.univ.filter fun k : K => (k : G) ∈ H).card : ℂ) *
        (Fintype.card H : ℂ)⁻¹) := by
  rw [charIdem, smul_mul_assoc, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.sum_mul,
    MonoidAlgebra.coeff_sum, Finset.sum_apply']
  congr 1
  have hterm : ∀ k : K, (MonoidAlgebra.single (k : G) ((χ k⁻¹ : ℂˣ) : ℂ) * charIdem H ϑ).coeff 1 =
      if (k : G) ∈ H then (Fintype.card H : ℂ)⁻¹ else 0 := by
    intro k
    rw [MonoidAlgebra.coeff_single_mul_apply, mul_one]
    split_ifs with hk
    · have hk' : (k : G)⁻¹ ∈ H := H.inv_mem hk
      rw [coeff_charIdem_of_mem H ϑ hk']
      have he : (⟨(k : G)⁻¹, hk'⟩ : H)⁻¹ = ⟨k, hk⟩ := Subtype.ext (inv_inv _)
      rw [he, ← hχ k hk, mul_left_comm, val_inv_mul_val, mul_one]
    · rw [coeff_charIdem_of_not_mem H ϑ fun h => hk (by simpa using H.inv_mem h), mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

theorem coeff_avgElem_one_ne_zero
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h)
    (hχ : ∀ k : K, ∀ hk : (k : G) ∈ H, χ k = ϑ ⟨k, hk⟩) :
    (avgElem H ϑ K χ J).coeff 1 ≠ 0 := by
  rw [coeff_avgElem_one K χ hconj, coeff_charIdem_mul_charIdem_one K χ hχ]
  have hpos : 0 < (Finset.univ.filter fun k : K => (k : G) ∈ H).card :=
    Finset.card_pos.mpr ⟨1, by simp [H.one_mem]⟩
  have h1 : ((Finset.univ.filter fun k : K => (k : G) ∈ H).card : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact mul_ne_zero (card_ne_zero J) (mul_ne_zero (inv_ne_zero (card_ne_zero K))
    (mul_ne_zero h1 (inv_ne_zero (card_ne_zero H))))

/-! ### Representations -/

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W)

theorem asAlgebraHom_charIdem_apply {v : W} (hv : ∀ h : H, ρ h v = ((ϑ h : ℂˣ) : ℂ) • v) :
    ρ.asAlgebraHom (charIdem H ϑ) v = v := by
  rw [charIdem, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, hv, smul_smul,
    val_inv_mul_val, one_smul, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (card_ne_zero H), one_smul]

theorem apply_asAlgebraHom_charIdem (k : K) (w : W) :
    ρ k (ρ.asAlgebraHom (charIdem K χ) w) = ((χ k : ℂˣ) : ℂ) • ρ.asAlgebraHom (charIdem K χ) w := by
  have := congrArg (fun A => ρ.asAlgebraHom A w) (single_mul_charIdem K χ k)
  simpa only [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single_one, map_smul,
    LinearMap.smul_apply] using this

/-- **Propagation through a Heisenberg pair.** Let `H ≤ J` be subgroups of a finite group `G` and
`ϑ` a character of `H` such that `J` normalizes `H` and fixes `ϑ`, the form `(x, y) ↦ ϑ⁅x, y⁆` has
radical `H` in `J`, and every element intertwining `ϑ` lies in `J`. If a representation `ρ` of
`G` has a nonzero `ϑ`-eigenvector, then it has a nonzero `χ`-eigenvector for every character `χ`
of a subgroup `K` agreeing with `ϑ` on `K ∩ H`. -/
theorem exists_eigenvector (hHJ : H ≤ J)
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : G) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h)
    (hrad : ∀ x ∈ J, x ∉ H → ∃ y ∈ J, ∃ hm : ⁅x, y⁆ ∈ H, ϑ ⟨_, hm⟩ ≠ 1)
    (hint : characterSelfIntertwining ϑ ⊆ (J : Set G))
    (hχ : ∀ k : K, ∀ hk : (k : G) ∈ H, χ k = ϑ ⟨k, hk⟩)
    {v : W} (hv0 : v ≠ 0) (hv : ∀ h : H, ρ h v = ((ϑ h : ℂˣ) : ℂ) • v) :
    ∃ w : W, w ≠ 0 ∧ ∀ k : K, ρ k w = ((χ k : ℂˣ) : ℂ) • w := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall] at hcon
  have hzero : ∀ y : J, ρ.asAlgebraHom (charIdem K χ) (ρ y v) = 0 := by
    intro y
    by_contra hne
    obtain ⟨k, hk⟩ := hcon _ hne
    exact hk (apply_asAlgebraHom_charIdem K χ ρ k _)
  have hz : ρ.asAlgebraHom (avgElem H ϑ K χ J) v = 0 := by
    rw [avgElem, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [conjIdem, map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single_one,
      asAlgebraHom_charIdem_apply ρ hv, hzero, map_zero]
  rw [avgElem_eq_smul_charIdem K χ hHJ hconj hrad hint, map_smul, LinearMap.smul_apply,
    asAlgebraHom_charIdem_apply ρ hv, smul_eq_zero] at hz
  rcases hz with hz | hz
  · exact mul_ne_zero (card_ne_zero H) (coeff_avgElem_one_ne_zero K χ hconj hχ) hz
  · exact hv0 hz

/-! ### Descent to a finite quotient -/

section Descent

/-- A homomorphism `ψ` whose kernel contains that of `φ`, viewed on the range of `φ`. -/
def rangeLift {A B C : Type*} [Group A] [Group B] [Group C] (φ : A →* B) (ψ : A →* C)
    (h : φ.ker ≤ ψ.ker) : φ.range →* C :=
  φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective
    ⟨ψ, by rwa [MonoidHom.ker_rangeRestrict]⟩

theorem rangeLift_apply {A B C : Type*} [Group A] [Group B] [Group C] (φ : A →* B)
    (ψ : A →* C) (h : φ.ker ≤ ψ.ker) (a : A) (ha : φ a ∈ φ.range) :
    rangeLift φ ψ h ⟨φ a, ha⟩ = ψ a :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a

variable {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]

/-- The map from a subgroup of `Γ` to `Γ ⧸ N`. -/
abbrev imageMap (X : Subgroup Γ) : X →* Γ ⧸ N := (QuotientGroup.mk' N).comp X.subtype

theorem mk_mem_range_imageMap_iff {X : Subgroup Γ} (hNX : N ≤ X) (g : Γ) :
    (g : Γ ⧸ N) ∈ (imageMap N X).range ↔ g ∈ X := by
  constructor
  · rintro ⟨x, hx⟩
    change ((x : Γ) : Γ ⧸ N) = g at hx
    have h1 : (x : Γ)⁻¹ * g ∈ N := QuotientGroup.eq.mp hx
    have h2 := X.mul_mem x.2 (hNX h1)
    simpa using h2
  · intro hg
    exact ⟨⟨g, hg⟩, rfl⟩

/-- `exists_eigenvector` for a group `Γ` with a normal subgroup `N` of finite index, contained in
`H`, on which `ϑ` is trivial: everything descends to the finite group `Γ ⧸ N`, acting on the
`N`-fixed vectors. -/
theorem exists_eigenvector_of_quotient [N.FiniteIndex] {H J K : Subgroup Γ} (hNH : N ≤ H)
    (hHJ : H ≤ J) (ϑ : H →* ℂˣ) (hϑN : ∀ (n : Γ) (hn : n ∈ N), ϑ ⟨n, hNH hn⟩ = 1)
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : Γ) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h)
    (hrad : ∀ x ∈ J, x ∉ H → ∃ y ∈ J, ∃ hm : ⁅x, y⁆ ∈ H, ϑ ⟨_, hm⟩ ≠ 1)
    (hint : characterSelfIntertwining ϑ ⊆ (J : Set Γ))
    (χ : K →* ℂˣ) (hχ : ∀ k : K, ∀ hk : (k : Γ) ∈ H, χ k = ϑ ⟨k, hk⟩)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ Γ W)
    {v : W} (hv0 : v ≠ 0) (hv : ∀ h : H, ρ h v = ((ϑ h : ℂˣ) : ℂ) • v) :
    ∃ w : W, w ≠ 0 ∧ ∀ k : K, ρ k w = ((χ k : ℂˣ) : ℂ) • w := by
  classical
  let : Fintype (Γ ⧸ N) := Fintype.ofFinite _
  have hkerH : (imageMap N H).ker ≤ ϑ.ker := by
    intro h hh
    rw [MonoidHom.mem_ker] at hh ⊢
    have hN : (h : Γ) ∈ N := (QuotientGroup.eq_one_iff _).mp hh
    have := hϑN h hN
    rwa [Subtype.coe_eta] at this
  have hkerK : (imageMap N K).ker ≤ χ.ker := by
    intro k hk
    rw [MonoidHom.mem_ker] at hk ⊢
    have hkN : (k : Γ) ∈ N := (QuotientGroup.eq_one_iff _).mp hk
    rw [hχ k (hNH hkN)]
    exact hϑN _ hkN
  have hmemH : ∀ g : Γ, (g : Γ ⧸ N) ∈ (imageMap N H).range ↔ g ∈ H :=
    mk_mem_range_imageMap_iff N hNH
  have hmemJ : ∀ g : Γ, (g : Γ ⧸ N) ∈ (imageMap N J).range ↔ g ∈ J :=
    mk_mem_range_imageMap_iff N (hNH.trans hHJ)
  have hϑ'' : ∀ (x : (imageMap N H).range) (h : Γ) (hh : h ∈ H), (x : Γ ⧸ N) = h →
      rangeLift _ ϑ hkerH x = ϑ ⟨h, hh⟩ := by
    rintro ⟨x, hx⟩ h hh rfl
    exact rangeLift_apply _ ϑ hkerH ⟨h, hh⟩ hx
  have hH'J' : (imageMap N H).range ≤ (imageMap N J).range := by
    rintro _ ⟨h, rfl⟩
    exact (hmemJ h).mpr (hHJ h.2)
  have hconj' : ∀ y ∈ (imageMap N J).range, ∀ h : (imageMap N H).range,
      ∃ hm : y * (h : Γ ⧸ N) * y⁻¹ ∈ (imageMap N H).range,
        rangeLift _ ϑ hkerH ⟨_, hm⟩ = rangeLift _ ϑ hkerH h := by
    rintro yq hyq ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective yq
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    have hy := (hmemJ y).mp hyq
    have hh := (hmemH h).mp hx
    obtain ⟨hm, he⟩ := hconj y hy ⟨h, hh⟩
    have hm' : (y : Γ ⧸ N) * (h : Γ ⧸ N) * (y : Γ ⧸ N)⁻¹ ∈ (imageMap N H).range :=
      (hmemH _).mpr hm
    refine ⟨hm', ?_⟩
    calc rangeLift _ ϑ hkerH ⟨_, hm'⟩ = ϑ ⟨_, hm⟩ := hϑ'' _ _ hm rfl
      _ = ϑ ⟨h, hh⟩ := he
      _ = rangeLift _ ϑ hkerH ⟨_, hx⟩ := (hϑ'' _ h hh rfl).symm
  have hrad' : ∀ x ∈ (imageMap N J).range, x ∉ (imageMap N H).range →
      ∃ y ∈ (imageMap N J).range, ∃ hm : ⁅x, y⁆ ∈ (imageMap N H).range,
        rangeLift _ ϑ hkerH ⟨_, hm⟩ ≠ 1 := by
    intro xq hxqJ hxqH
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective xq
    obtain ⟨y, hy, hm, hne⟩ :=
      hrad x ((hmemJ x).mp hxqJ) (fun h => hxqH ((hmemH x).mpr h))
    have hc : ⁅(x : Γ ⧸ N), (y : Γ ⧸ N)⁆ = ((⁅x, y⁆ : Γ) : Γ ⧸ N) := by
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have hm' : ⁅(x : Γ ⧸ N), (y : Γ ⧸ N)⁆ ∈ (imageMap N H).range := hc ▸ (hmemH _).mpr hm
    refine ⟨y, (hmemJ y).mpr hy, hm', ?_⟩
    rw [hϑ'' ⟨_, hm'⟩ _ hm hc]
    exact hne
  have hint' : characterSelfIntertwining (rangeLift _ ϑ hkerH) ⊆
      ((imageMap N J).range : Set (Γ ⧸ N)) := by
    intro gq hgq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
    refine (hmemJ g).mpr (hint ?_)
    intro h hh
    have hh' : (g : Γ ⧸ N) * (((⟨(h : Γ), (hmemH h).mpr h.2⟩ : (imageMap N H).range)) :
        Γ ⧸ N) * (g : Γ ⧸ N)⁻¹ ∈ (imageMap N H).range := (hmemH _).mpr hh
    have h1 := hgq ⟨_, (hmemH h).mpr h.2⟩ hh'
    have h2 : rangeLift _ ϑ hkerH ⟨_, hh'⟩ = ϑ ⟨_, hh⟩ := hϑ'' _ _ hh rfl
    have h3 : rangeLift _ ϑ hkerH ⟨_, (hmemH h).mpr h.2⟩ = ϑ h := hϑ'' _ _ h.2 rfl
    exact h2.symm.trans (h1.trans h3)
  have hχ' : ∀ k : (imageMap N K).range, ∀ hk : (k : Γ ⧸ N) ∈ (imageMap N H).range,
      rangeLift _ χ hkerK k = rangeLift _ ϑ hkerH ⟨k, hk⟩ := by
    rintro ⟨_, k, rfl⟩ hk
    have hkH : (k : Γ) ∈ H := (hmemH k).mp hk
    calc rangeLift _ χ hkerK ⟨_, _⟩ = χ k := rangeLift_apply _ χ hkerK k _
      _ = ϑ ⟨k, hkH⟩ := hχ k hkH
      _ = rangeLift _ ϑ hkerH ⟨_, hk⟩ := (hϑ'' _ _ hkH rfl).symm
  let W' : Submodule ℂ W :=
    { carrier := {w | ∀ n ∈ N, ρ n w = w}
      add_mem' := fun {a b} ha hb n hn => by rw [map_add, ha n hn, hb n hn]
      zero_mem' := fun n _ => map_zero _
      smul_mem' := fun c w hw n hn => by rw [map_smul, hw n hn] }
  have hmaps : ∀ g : Γ, ∀ w ∈ W', ρ g w ∈ W' := by
    intro g w hw n hn
    have hc : g⁻¹ * n * g ∈ N := ‹N.Normal›.conj_mem' n hn g
    have he : n * g = g * (g⁻¹ * n * g) := by group
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hw _ hc]
  let σ : Γ →* Module.End ℂ W' :=
    { toFun := fun g => (ρ g).restrict (hmaps g)
      map_one' := by
        refine LinearMap.ext fun w => Subtype.ext ?_
        simp
      map_mul' := fun g g' => by
        refine LinearMap.ext fun w => Subtype.ext ?_
        simp [Module.End.mul_apply] }
  have hσN : N ≤ σ.ker := by
    intro n hn
    rw [MonoidHom.mem_ker]
    refine LinearMap.ext fun w => Subtype.ext ?_
    exact w.2 n hn
  let ρ' : Representation ℂ (Γ ⧸ N) W' := QuotientGroup.lift N σ hσN
  let v' : W' := ⟨v, fun n hn => by rw [hv ⟨n, hNH hn⟩, hϑN n hn, Units.val_one, one_smul]⟩
  have hv0' : v' ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  have hv' : ∀ h : (imageMap N H).range,
      ρ' h v' = ((rangeLift _ ϑ hkerH h : ℂˣ) : ℂ) • v' := by
    rintro ⟨hq, hhq⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective hq
    have hh := (hmemH h).mp hhq
    apply Subtype.ext
    rw [hϑ'' _ h hh rfl]
    exact hv ⟨h, hh⟩
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector _ (rangeLift _ χ hkerK) ρ' hH'J' hconj' hrad' hint'
    hχ' hv0' hv'
  refine ⟨w, fun h => hw0 (Subtype.ext h), fun k => ?_⟩
  have hk' : ((k : Γ) : Γ ⧸ N) ∈ (imageMap N K).range := ⟨k, rfl⟩
  have h1 := congrArg Subtype.val (hw ⟨_, hk'⟩)
  have h2 : rangeLift _ χ hkerK ⟨_, hk'⟩ = χ k := rangeLift_apply _ χ hkerK k hk'
  rw [h2] at h1
  exact h1

end Descent

/-! ### Inside a subgroup of an ambient group -/

section Ambient

variable {Γ : Type*} [Group Γ]

/-- `exists_eigenvector_of_quotient` inside a subgroup `U` of an ambient group `Γ`: `N ≤ H ≤ J ≤ U`
and `K ≤ U`, with `N` normalized by `U` and of finite index in `U`, `ϑ` trivial on `N`, and
every element of `U` intertwining `ϑ` lying in `J`. -/
theorem exists_eigenvector_of_le {U N H J K : Subgroup Γ} (hNH : N ≤ H) (hHJ : H ≤ J)
    (hJU : J ≤ U) (hKU : K ≤ U) (hNU : ∀ u ∈ U, ∀ n ∈ N, u * n * u⁻¹ ∈ N)
    [(N.subgroupOf U).FiniteIndex]
    (ϑ : H →* ℂˣ) (hϑN : ∀ (n : Γ) (hn : n ∈ N), ϑ ⟨n, hNH hn⟩ = 1)
    (hconj : ∀ y ∈ J, ∀ h : H, ∃ hm : y * (h : Γ) * y⁻¹ ∈ H, ϑ ⟨_, hm⟩ = ϑ h)
    (hrad : ∀ x ∈ J, x ∉ H → ∃ y ∈ J, ∃ hm : ⁅x, y⁆ ∈ H, ϑ ⟨_, hm⟩ ≠ 1)
    (hint : ∀ g ∈ U, g ∈ characterSelfIntertwining ϑ → g ∈ J)
    (χ : K →* ℂˣ) (hχ : ∀ k : K, ∀ hk : (k : Γ) ∈ H, χ k = ϑ ⟨k, hk⟩)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ Γ W)
    {v : W} (hv0 : v ≠ 0) (hv : ∀ h : H, ρ h v = ((ϑ h : ℂˣ) : ℂ) • v) :
    ∃ w : W, w ≠ 0 ∧ ∀ k : K, ρ k w = ((χ k : ℂˣ) : ℂ) • w := by
  have hHU : H ≤ U := hHJ.trans hJU
  have : (N.subgroupOf U).Normal :=
    ⟨fun n hn u => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact hNU u u.2 n hn⟩
  let ϑU : H.subgroupOf U →* ℂˣ := ϑ.comp (Subgroup.subgroupOfEquivOfLe hHU).toMonoidHom
  let χU : K.subgroupOf U →* ℂˣ := χ.comp (Subgroup.subgroupOfEquivOfLe hKU).toMonoidHom
  have hϑU : ∀ (h : U) (hh : h ∈ H.subgroupOf U), ϑU ⟨h, hh⟩ = ϑ ⟨h, hh⟩ := fun _ _ => rfl
  have hNH' : N.subgroupOf U ≤ H.subgroupOf U := Subgroup.subgroupOf_mono _ hNH
  have hHJ' : H.subgroupOf U ≤ J.subgroupOf U := Subgroup.subgroupOf_mono _ hHJ
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector_of_quotient (N.subgroupOf U) hNH' hHJ' ϑU
    (fun n hn => hϑN n hn)
    (fun y hy h => by
      obtain ⟨hm, he⟩ := hconj y hy ⟨h, h.2⟩
      exact ⟨hm, he⟩)
    (fun x hxJ hxH => by
      obtain ⟨y, hy, hm, hne⟩ := hrad x hxJ hxH
      exact ⟨⟨y, hJU hy⟩, hy, hm, hne⟩)
    (fun g hg => by
      refine hint g g.2 fun h hh => ?_
      have h1 := hg ⟨⟨h, hHU h.2⟩, h.2⟩ hh
      exact h1)
    χU (fun k hk => hχ ⟨k, k.2⟩ hk) (ρ.comp U.subtype) hv0 (fun h => hv ⟨h, h.2⟩)
  exact ⟨w, hw0, fun k => hw ⟨⟨k, hKU k.2⟩, k.2⟩⟩

end Ambient

end CharacterPropagation

end Langlands.BushnellKutzko
