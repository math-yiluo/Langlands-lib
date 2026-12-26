import Langlands.Endoscopy.GenericIntertwining.QuadraticRootBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.LocallyConstant.Basic

/-! # Constructing the pinned action in a signed triangular basis -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalFold ClassicalPinned ClassicalWeight LiftScalar ArtinBlocks
open SignedOrbit (character sign)
open scoped Classical

universe u v

namespace ArtinBlocks

variable {G : Type u} [Group G] [TopologicalSpace G] {V : Type v} [AddCommGroup V]
  [Module ℂ V] {ι : Type} (η : G →ₜ* ℂˣ) (s : ι → Bool) (b : Module.Basis ι ℂ V)

private def diagonalAction : Representation ℂ G V where
  toFun g := b.constr ℂ fun j => (character η (s j) g : ℂ) • b j
  map_one' := by
    apply b.ext
    intro j
    simp
  map_mul' g h := by
    apply b.ext
    intro j
    simp [Module.End.mul_apply, smul_smul, mul_comm]

private lemma act (g : G) (j : ι) :
    diagonalAction η s b g (b j) = (character η (s j) g : ℂ) • b j :=
  b.constr_basis ℂ _ j

private lemma char_sq (hs : η ^ 2 = 1) (g : G) : (η g : ℂ) ^ 2 = 1 := by
  have he := congrArg (fun f : G →ₜ* ℂˣ => (f g : ℂ)) hs
  simpa [pow_two] using he

private lemma action_cont [FiniteDimensional ℂ V] (hs : η ^ 2 = 1) :
    (FiniteRepresentation.of (diagonalAction η s b)).IsContinuous := by
  have hc : IsLocallyConstant (diagonalAction η s b) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hn : (η g : ℂ) ≠ -(η g : ℂ) := by
      intro he
      exact (η g).ne_zero (by linear_combination he / 2)
    have ho : IsOpen {x | (η x : ℂ) ≠ -(η g : ℂ)} :=
      isOpen_ne_fun (Units.continuous_val.comp η.continuous) continuous_const
    filter_upwards [ho.mem_nhds hn] with h hh
    have he : η h = η g := Units.ext ((sq_eq_sq_iff_eq_or_eq_neg.mp
      ((char_sq η hs h).trans (char_sq η hs g).symm)).resolve_right hh)
    apply b.ext
    intro j
    rw [act,act]
    cases s j <;> simp [character,he]
  let : TopologicalSpace (Module.End ℂ V) := moduleTopology ℂ (Module.End ℂ V)
  exact hc.continuous

private def rootVector [DecidableEq ι] (σ : ι → ι) (j : ι) : V :=
  if σ j = j then b j else if s j then b (σ j) - b j else b j + b (σ j)

private lemma root_span [DecidableEq ι] {σ : ι → ι} (hi : Function.Involutive σ)
    (hm : ∀ j, σ j ≠ j → s (σ j) = !(s j)) :
    ⊤ ≤ Submodule.span ℂ (Set.range (rootVector s b σ)) := by
  let S := Submodule.span ℂ (Set.range (rootVector s b σ))
  have h (j : ι) : rootVector s b σ j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change b j ∈ S
  by_cases hj : σ j = j
  · simpa only [rootVector,ite_eq_left hj] using h j
  have hd : (2 : ℂ) • b j ∈ S := by
    have h₁ := h j
    have h₂ := h (σ j)
    simp only [rootVector,hi j,ite_eq_right hj,ite_eq_right (Ne.symm hj),hm j hj] at h₁ h₂
    rw [two_smul]
    cases he : s j <;> simp [he] at h₁ h₂
    · convert S.add_mem h₁ h₂ using 1
      abel
    · convert S.sub_mem h₂ h₁ using 1
      abel
  simpa using S.smul_mem (2 : ℂ)⁻¹ hd

private lemma root_act [DecidableEq ι] (hs : η ^ 2 = 1) {σ : ι → ι} (hi : Function.Involutive σ)
    (hm : ∀ j, σ j ≠ j → s (σ j) = !(s j)) (g : G) (j : ι) :
    diagonalAction η s b g (rootVector s b σ j) =
      if η g = 1 then rootVector s b σ j
      else (if σ j = j then sign (s j) else (1 : ℂ)) • rootVector s b σ (σ j) := by
  by_cases hg : η g = 1
  · have he : diagonalAction η s b g = 1 := by
      apply b.ext
      intro l
      rw [act]
      cases s l <;> simp [character,hg]
    rw [he, Module.End.one_apply, ite_eq_left hg]
  have hn : (η g : ℂ) = -1 :=
    (sq_eq_one_iff.mp (char_sq η hs g)).resolve_left (fun e => hg (Units.ext e))
  rw [ite_eq_right hg]
  by_cases hj : σ j = j
  · rw [ite_eq_left hj, hj]
    cases he : s j <;> simp [rootVector,hj,act,he,character,sign,hn]
  simp only [rootVector,hi j,ite_eq_right hj,ite_eq_right (Ne.symm hj),hm j hj,one_smul]
  cases he : s j <;> simp [act,hm j hj,he,character,hn,sub_eq_add_neg]

private lemma action_sq (hs : η ^ 2 = 1) (g : G) :
    diagonalAction η s b g * diagonalAction η s b g = 1 := by
  apply b.ext
  intro j
  rw [Module.End.mul_apply,act,map_smul,act,smul_smul,← sq,Module.End.one_apply]
  cases s j <;> simp [character,char_sq η hs g]

end ArtinBlocks

theorem quadraticRootBasis : QuadraticRootBasisStatement.{u,v} := by
  intro G _ _ η hη k n L β mark hm V _ _ _ w A τ h
  obtain ⟨σ,hi,hσ,hs,hfix⟩ := hm
  obtain ⟨f,b,hu,hd⟩ := h
  let e := b.reindex f
  let ρ := diagonalAction η mark e
  refine ⟨FiniteRepresentation.of ρ,action_cont η mark e hη,?_,?_⟩
  · let B := basisOfTopLeSpanOfCardEqFinrank (rootVector mark e σ) (root_span mark e hi hs)
      (Module.finrank_eq_card_basis e).symm
    have hB : ⇑B = rootVector mark e σ := coe_basisOfTopLeSpanOfCardEqFinrank ..
    refine ⟨σ,B,fun j => if σ j = j then sign (mark j) else 1,hσ,?_,?_,?_⟩
    · intro j
      by_cases hj : σ j = j
      · rw [hj]
        cases hm : mark j <;> simp [hj,hm,sign]
      · simp [hi j,hj,Ne.symm hj]
    · intro j hj
      simp [hj,hfix j hj,sign]
    · intro g j
      change ρ g (B j) = if η g = 1 then B j else
        (if σ j = j then sign (mark j) else (1 : ℂ)) • B (σ j)
      rw [hB]
      exact root_act η mark e hη hi hs g j
  · refine ⟨LinearEquiv.refl ℂ V, A * ρ w, ?_, f,b,?_⟩
    · change A = A * ρ w * (LinearEquiv.refl ℂ V).conj (ρ w)
      rw [LinearEquiv.conj_refl,mul_assoc,action_sq η mark e hη,mul_one]
    have hw (j) : ρ w (b j) = (character η (mark (f j)) w : ℂ) • b j := by
      simpa only [e,Module.Basis.reindex_apply,Equiv.symm_apply_apply] using
        act η mark e w (f j)
    have entry (i j) : LinearMap.toMatrix b b (A * ρ w) i j =
        (character η (mark (f j)) w : ℂ) * LinearMap.toMatrix b b A i j := by
      rw [LinearMap.toMatrix_apply,Module.End.mul_apply,hw,map_smul,map_smul,
        Finsupp.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply]
    constructor
    · intro i j hji
      rw [entry,hu hji,mul_zero]
    intro j
    rw [entry,hd,mul_left_comm,← sq]
    cases mark (f j) <;> simp [character,char_sq η hη w]

end Langlands.Endoscopy.GenericIntertwining
