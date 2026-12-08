import Langlands.Algebra.CentralSimple.SymmetricCentralizerCongruence
import Langlands.Global.AdelicFunctoriality.MixedWeakApproximation
import Langlands.Global.AdelicGroupLocalPoints

/-! # Global symmetric elements of a centralizer in prescribed local congruence classes -/

noncomputable section

open scoped TensorProduct
open NumberField IsDedekindDomain

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic
open Langlands.Global (Place placeCompletion)

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {B : Type u} [Ring B] [Algebra F B]
  [FiniteDimensional F B] [Nontrivial B] (τ : FirstKindInvolution F B) (γ : B)

/-- `exists_isOpen_coord_symmetricCentralizer_congruent` at a place of a number field. -/
theorem exists_place_coord_symmetricCentralizer_congruent {J : Type*} [Fintype J]
    (e : Module.Basis J F (symmetricCentralizer τ γ)) (v : Place F)
    (m : (placeCompletion F v ⊗[F] B)ˣ)
    (hm : τ.baseChange (placeCompletion F v) (m : placeCompletion F v ⊗[F] B) = m)
    (hmg : (m : placeCompletion F v ⊗[F] B) * ((1 : placeCompletion F v) ⊗ₜ[F] γ) =
      ((1 : placeCompletion F v) ⊗ₜ[F] γ) * m) :
    ∃ W : J → Set (placeCompletion F v), (∀ j, IsOpen (W j) ∧ (W j).Nonempty) ∧
      ∀ c : J → placeCompletion F v, (∀ j, c j ∈ W j) → c ≠ 0 ∧
        (IsUnit (symmetricCentralizerCoord τ γ e (placeCompletion F v) c) →
          ∃ t : (placeCompletion F v ⊗[F] B)ˣ,
            (t : placeCompletion F v ⊗[F] B) * ((1 : placeCompletion F v) ⊗ₜ[F] γ) =
              ((1 : placeCompletion F v) ⊗ₜ[F] γ) * t ∧
            symmetricCentralizerCoord τ γ e (placeCompletion F v) c =
              (t : placeCompletion F v ⊗[F] B) * m *
                τ.baseChange (placeCompletion F v) (t : placeCompletion F v ⊗[F] B)) := by
  rcases v with w | w
  · let _ : NontriviallyNormedField w.Completion :=
      { (inferInstance : NormedField w.Completion) with
        non_trivial := by
          refine ⟨2, ?_⟩
          have h2 := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
            (map_zero (InfinitePlace.Completion.extensionEmbedding w)) (2 : w.Completion)
          rw [← h2]
          norm_num only [map_ofNat, Complex.norm_ofNat] }
    have : CharZero w.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
    exact exists_isOpen_coord_symmetricCentralizer_congruent τ γ e w.Completion two_ne_zero
      m hm hmg
  · let _ : NontriviallyNormedField (w.adicCompletion F) :=
      Valued.toNontriviallyNormedField (w.adicCompletion F) (WithZero (Multiplicative ℤ))
    have : CharZero (w.adicCompletion F) :=
      charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective
    exact exists_isOpen_coord_symmetricCentralizer_congruent τ γ e (w.adicCompletion F)
      two_ne_zero m hm hmg

/-- **Weak approximation in the symmetric centralizer.** Let `B` be a finite-dimensional
nonzero algebra over a number field `F` with an involution `τ`, let `γ ∈ B`, and let `S` be a
finite set of finite places. Given at every place `v` a `τ`-symmetric unit `m_v` of
`F_v ⊗[F] B` commuting with `1 ⊗ γ`, there is a nonzero `τ`-symmetric `s ∈ B` commuting with
`γ` such that at every infinite place and every place of `S`, if `1 ⊗ s` is a unit then
`1 ⊗ s = t m_v τ_v(t)` for a unit `t` of `F_v ⊗[F] B` commuting with `1 ⊗ γ`. -/
theorem exists_symmetricCentralizer_approx (S : Finset (Langlands.Global.FinitePlace F))
    (m : ∀ v : Place F, (placeCompletion F v ⊗[F] B)ˣ)
    (hm : ∀ v, τ.baseChange (placeCompletion F v) (m v : placeCompletion F v ⊗[F] B) = m v)
    (hmg : ∀ v, (m v : placeCompletion F v ⊗[F] B) * ((1 : placeCompletion F v) ⊗ₜ[F] γ) =
      ((1 : placeCompletion F v) ⊗ₜ[F] γ) * m v) :
    ∃ s ∈ symmetricCentralizer τ γ, s ≠ 0 ∧ ∀ v : Place F, (∀ w, v = .inr w → w ∈ S) →
      IsUnit ((1 : placeCompletion F v) ⊗ₜ[F] s) →
      ∃ t : (placeCompletion F v ⊗[F] B)ˣ,
        (t : placeCompletion F v ⊗[F] B) * ((1 : placeCompletion F v) ⊗ₜ[F] γ) =
          ((1 : placeCompletion F v) ⊗ₜ[F] γ) * t ∧
        (1 : placeCompletion F v) ⊗ₜ[F] s =
          (t : placeCompletion F v ⊗[F] B) * m v *
            τ.baseChange (placeCompletion F v) (t : placeCompletion F v ⊗[F] B) := by
  classical
  let e := Module.finBasis F (symmetricCentralizer τ γ)
  choose W hW hprop using fun v =>
    exists_place_coord_symmetricCentralizer_congruent τ γ e v (m v) (hm v) (hmg v)
  have happrox : ∀ j, ∃ x : F,
      (∀ p : S, algebraMap F (p.1.adicCompletion F) x ∈ W (.inr p.1) j) ∧
        ∀ w : InfinitePlace F, algebraMap F w.Completion x ∈ W (.inl w) j := fun j =>
    Langlands.Global.AdelicFunctoriality.exists_algebraMap_mem_open S
      (fun p => W (.inr p.1) j) (fun p => (hW _ j).1) (fun p => (hW _ j).2)
      (fun w => W (.inl w) j) (fun w => (hW _ j).1) (fun w => (hW _ j).2)
  choose x hxS hxI using happrox
  let s : symmetricCentralizer τ γ := ∑ j, x j • e j
  have hs : (s : B) = ∑ j, x j • ((e j : symmetricCentralizer τ γ) : B) := by
    simp only [s, Submodule.coe_sum, Submodule.coe_smul]
  have hcoord : ∀ v : Place F, symmetricCentralizerCoord τ γ e (placeCompletion F v)
      (fun j => algebraMap F (placeCompletion F v) (x j)) =
        (1 : placeCompletion F v) ⊗ₜ[F] (s : B) := by
    intro v
    rw [symmetricCentralizerCoord_algebraMap, hs]
  have hmemW : ∀ v : Place F, (∀ w, v = .inr w → w ∈ S) →
      ∀ j, algebraMap F (placeCompletion F v) (x j) ∈ W v j := by
    rintro (w | w) hv j
    · exact hxI j w
    · exact hxS j ⟨w, hv w rfl⟩
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  refine ⟨s, s.2, ?_, fun v hv hunit => ?_⟩
  · intro hs0
    have hs0' : ∑ j, x j • e j = 0 := (Submodule.coe_eq_zero).mp hs0
    have hx0 : x = 0 := funext fun j =>
      (Fintype.linearIndependent_iff.mp e.linearIndependent) x hs0' j
    apply (hprop (.inl w₀) _ (hmemW (.inl w₀) (fun w h => (Sum.inl_ne_inr h).elim))).1
    funext j
    simp [hx0]
  · obtain ⟨-, h⟩ := hprop v _ (hmemW v hv)
    rw [hcoord] at h
    exact h hunit

end Langlands.CentralSimple
