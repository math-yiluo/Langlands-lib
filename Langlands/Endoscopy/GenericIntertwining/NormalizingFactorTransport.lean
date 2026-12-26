import Langlands.Endoscopy.GenericIntertwining.FrameWeightTransportProof
import Langlands.Endoscopy.GenericIntertwining.RootFactorProduct
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData

/-! # Arthur's normalizing factors on conjugate pairs

Conjugation `L ↦ y L y⁻¹` is an order automorphism of the lattice of subgroups. It carries the
Levi subgroups containing `M` onto those containing `y M y⁻¹`, the root Levi subgroups of `M`
onto those of `y M y⁻¹` (`isRootLevi_conjugateSubgroup_iff`) and, for parabolic subgroups with
`y Q y⁻¹ = Q₁` and `y Q' y⁻¹ = Q₁'`, the root Levi subgroups separating `Q` and `Q'` onto those
separating `Q₁` and `Q₁'` (`bijOn_separatingLevis`).

Let `x` be a lift with representative `y` read in a faithful frame as the Tits matrix of
a valid signed permutation `a`. If `a` carries the split central cocharacters onto those
of the target Levi datum, the frame weights of `y L y⁻¹` are the images of those of `L`
under `weightTransport a` (`frameWeightTransport`). Hence Arthur's normalizing factor for
the frame weight data of `D.M` at `(Q, Q')` equals that for the transported data of `E.M`
at the conjugate pair
`(Q₁, Q₁')` (`normalizingFactor_frameWeightData_transport`).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne

universe u v g r t w

section Conjugation

variable {G : Type g} [Group G]

theorem conjugateSubgroup_mul' (a b : G) (H : Subgroup G) :
    conjugateSubgroup (a * b) H = conjugateSubgroup a (conjugateSubgroup b H) := by
  ext z
  simp only [mem_conjugateSubgroup, mul_inv_rev, mul_assoc]

@[simp]
theorem conjugateSubgroup_inv_conjugateSubgroup (y : G) (H : Subgroup G) :
    conjugateSubgroup y⁻¹ (conjugateSubgroup y H) = H := by
  rw [← conjugateSubgroup_mul']
  ext z
  simp only [mem_conjugateSubgroup, inv_mul_cancel, inv_one, one_mul, mul_one]

theorem conjugateSubgroup_injective (y : G) : Function.Injective (conjugateSubgroup y) :=
  fun A B h => by
    rw [← conjugateSubgroup_inv_conjugateSubgroup y A, h,
      conjugateSubgroup_inv_conjugateSubgroup]

theorem conjugateSubgroup_le_conjugateSubgroup_iff (y : G) {A B : Subgroup G} :
    conjugateSubgroup y A ≤ conjugateSubgroup y B ↔ A ≤ B := by
  constructor
  · intro h z hz
    have hz' : y * z * y⁻¹ ∈ conjugateSubgroup y A := by
      rw [mem_conjugateSubgroup]
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hz
    have := h hz'
    rw [mem_conjugateSubgroup] at this
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using this
  · intro h z hz
    rw [mem_conjugateSubgroup] at hz ⊢
    exact h hz

theorem conjugateSubgroup_inf (y : G) (A B : Subgroup G) :
    conjugateSubgroup y (A ⊓ B) = conjugateSubgroup y A ⊓ conjugateSubgroup y B := by
  ext z
  simp only [mem_conjugateSubgroup, Subgroup.mem_inf]

/-- A subgroup given by the membership condition `g ∈ A ↔ y g y⁻¹ ∈ B` is `y A y⁻¹ = B`. -/
theorem conjugateSubgroup_eq_of_forall {y : G} {A B : Subgroup G}
    (h : ∀ g : G, g ∈ A ↔ y * g * y⁻¹ ∈ B) : conjugateSubgroup y A = B := by
  ext z
  rw [mem_conjugateSubgroup, h]
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

variable [TopologicalSpace G] {ι : Type w} (std : ι → Parabolic G)

theorem mem_levisContaining_conjugateSubgroup (y : G) {M L : Subgroup G}
    (hL : L ∈ levisContaining std M) :
    conjugateSubgroup y L ∈ levisContaining std (conjugateSubgroup y M) := by
  obtain ⟨hML, i, g, hg⟩ := hL
  exact ⟨(conjugateSubgroup_le_conjugateSubgroup_iff y).mpr hML, i, y * g,
    by rw [conjugateSubgroup_mul', hg]⟩

theorem isRootLevi_conjugateSubgroup (y : G) {M L : Subgroup G} (hL : IsRootLevi std M L) :
    IsRootLevi std (conjugateSubgroup y M) (conjugateSubgroup y L) := by
  obtain ⟨hmem, hne, hmin⟩ := hL
  refine ⟨mem_levisContaining_conjugateSubgroup std y hmem,
    fun h => hne (conjugateSubgroup_injective y h), fun L' hL' hle => ?_⟩
  have hL'' := mem_levisContaining_conjugateSubgroup std y⁻¹ hL'
  rw [conjugateSubgroup_inv_conjugateSubgroup] at hL''
  have hle' : conjugateSubgroup y⁻¹ L' ≤ L := by
    rw [← conjugateSubgroup_inv_conjugateSubgroup y L]
    exact (conjugateSubgroup_le_conjugateSubgroup_iff y⁻¹).mpr hle
  have hL' : conjugateSubgroup y (conjugateSubgroup y⁻¹ L') = L' := by
    simpa only [inv_inv] using conjugateSubgroup_inv_conjugateSubgroup y⁻¹ L'
  rcases hmin _ hL'' hle' with h | h
  · exact Or.inl (by rw [← hL', h])
  · exact Or.inr (by rw [← hL', h])

theorem isRootLevi_conjugateSubgroup_iff (y : G) {M L : Subgroup G} :
    IsRootLevi std (conjugateSubgroup y M) (conjugateSubgroup y L) ↔ IsRootLevi std M L := by
  refine ⟨fun h => ?_, isRootLevi_conjugateSubgroup std y⟩
  simpa only [conjugateSubgroup_inv_conjugateSubgroup] using
    isRootLevi_conjugateSubgroup std y⁻¹ h

/-- Conjugation by `y` maps the root Levi subgroups separating `Q` and `Q'` bijectively onto
those separating `Q₁` and `Q₁'`, when `y M y⁻¹ = M₁`, `y Q.P y⁻¹ = Q₁.P` and
`y Q'.P y⁻¹ = Q₁'.P`. -/
theorem bijOn_separatingLevis (y : G) {M M₁ : Subgroup G} {Q Q' : LeviParabolic M}
    {Q₁ Q₁' : LeviParabolic M₁} (hM : conjugateSubgroup y M = M₁)
    (hQ : conjugateSubgroup y Q.P = Q₁.P) (hQ' : conjugateSubgroup y Q'.P = Q₁'.P) :
    Set.BijOn (conjugateSubgroup y) (separatingLevis std M Q Q')
      (separatingLevis std M₁ Q₁ Q₁') := by
  subst hM
  have key : ∀ L, conjugateSubgroup y L ∈ separatingLevis std (conjugateSubgroup y M) Q₁ Q₁' ↔
      L ∈ separatingLevis std M Q Q' := by
    intro L
    change IsRootLevi std (conjugateSubgroup y M) _ ∧ Q₁.P ⊓ _ ≠ Q₁'.P ⊓ _ ↔ IsRootLevi std M L ∧ Q.P ⊓ L ≠ Q'.P ⊓ L
    rw [← hQ, ← hQ', isRootLevi_conjugateSubgroup_iff, ← conjugateSubgroup_inf,
      ← conjugateSubgroup_inf, (conjugateSubgroup_injective y).ne_iff]
  refine ⟨fun L hL => (key L).mpr hL, (conjugateSubgroup_injective y).injOn, fun L₁ hL₁ => ?_⟩
  have h₁ : conjugateSubgroup y (conjugateSubgroup y⁻¹ L₁) = L₁ := by
    simpa only [inv_inv] using conjugateSubgroup_inv_conjugateSubgroup y⁻¹ L₁
  exact ⟨conjugateSubgroup y⁻¹ L₁, (key _).mp (h₁.symm ▸ hL₁), h₁⟩

end Conjugation

section Transport

variable {k : Kind} {n : ℕ} {K : Type r} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G]

/-- **Normalizing factors on conjugate pairs.** Let `A` be a faithful frame, `a` a signed
permutation valid for `k`, and `x : Lift D E` a lift read as the Tits matrix of `a`. Assume
`a` carries the split central cocharacters of `M̂` onto those of `M̂'`. For `Q, Q'` with Levi
factor `D.M` transported by `x` to `Q₁, Q₁'`, Arthur's normalizing factor of the frame weight data
`(M̂, wt, pair)` at `(Q, Q')` equals that of the transported data
`(M̂', a ∘ wt, pair ∘ (weightTransport a)⁻¹)` at `(Q₁, Q₁')`. -/
theorem normalizingFactor_frameWeightData_transport {κ : Type w} (std : κ → Parabolic G)
    (A : Frame k n K G) (Mhat Mhat' : Levi k n) {D E : Parabolic G} (x : Lift D E)
    (a : Signed n) (hA : A.Faithful) (ha : a.valid k) (hx : A.read x.rep = matrix k K a)
    (hsplit : ∀ y, a.act y ∈ Mhat'.splitCenter ↔ y ∈ Mhat.splitCenter)
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {Ex : Extension F}
    (C : Conventions.{u,v} F Ex) {ι : Type t} [Fintype ι] (wt : ι → Lattice n)
    (pair : Weight n → Pair.{u,v} F Ex)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) (s : ι → ℂ)
    {Q Q' : LeviParabolic D.M} {Q₁ Q₁' : LeviParabolic E.M}
    (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁') :
    normalizingFactor std D.M C (frameWeightData A Mhat wt pair cont) s Q Q' =
      normalizingFactor std E.M C
        (frameWeightData A Mhat' (fun i => a.act (wt i))
          (fun β => pair ((weightTransport a).symm β))
          (fun β => cont ((weightTransport a).symm β))) s Q₁ Q₁' := by
  have hW := (frameWeightTransport.{g, r, 0} A Mhat Mhat' x a hA ha hx hsplit).1
  have hM : conjugateSubgroup x.rep D.M = E.M := conjugateSubgroup_eq_of_forall x.carries
  have hQ : conjugateSubgroup x.rep Q.P = Q₁.P := conjugateSubgroup_eq_of_forall h.parabolic
  have hQ' : conjugateSubgroup x.rep Q'.P = Q₁'.P := conjugateSubgroup_eq_of_forall h'.parabolic
  unfold normalizingFactor rootFactorProduct
  refine finprod_mem_eq_of_bijOn (conjugateSubgroup x.rep)
    (bijOn_separatingLevis std x.rep hM hQ hQ') fun L _ => ?_
  simp only [leviFactor, frameWeightData]
  rw [← hQ, ← conjugateSubgroup_inf, hW, Finset.prod_map]
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, blockExponent_weightTransport]

end Transport

end Langlands.Endoscopy.GenericIntertwining
