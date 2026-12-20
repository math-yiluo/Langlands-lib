import Langlands.Endoscopy.CoTempered.MixedCross

/-! # Proof of the gamma quotient for one mixed summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter _root_.Topology Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open CommonClosureWeilDeligne Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open scoped Classical

universe u

namespace MixedCross
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) {m n : ℕ}

/-- Precomposition with the lift in the Weil variable commutes with inserting the Artin norm. -/
theorem associatedArtinRep_conjugateA (s : QuadraticWeilLift F E)
    (B : ARep nonarchimedean (weilSubgroup F E) n) :
    associatedArtinRep (s.conjugateA B) = s.conjugateL (associatedArtinRep B) := by
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨w,d⟩
  change B.val ((s.action w,d),(artinNorm F E).diagonal w) =
    B.val ((s.action w,d),(artinNorm F E).diagonal (s.action w))
  rw [s.diagonal_action]

/-- A quotient of two gamma factors with a common first tensor factor and second factors
of equal infinitesimal parameter has no epsilon value. -/
theorem gamma_div (C : ARep nonarchimedean (weilSubgroup F E) m)
    (B B' : ARep nonarchimedean (weilSubgroup F E) n)
    (h : artinLambda F E (associatedArtinRep B) = artinLambda F E (associatedArtinRep B'))
    (z : ℂ) :
    gamma ψ μ C B z / gamma ψ μ C B' z =
      monodromyFactor.{u,u} F E (tensorL (associatedArtinRep C) (associatedArtinRep B)) z /
      monodromyFactor.{u,u} F E (tensorL (associatedArtinRep C) (associatedArtinRep B')) z := by
  refine normalizedGamma_div F E _ _ ψ μ 1 (fun w => ?_) z
  rw [one_mul, mul_one]
  change tensorGL (artinLambda F E (associatedArtinRep C) w,
      artinLambda F E (associatedArtinRep B) w) =
    tensorGL (artinLambda F E (associatedArtinRep C) w, artinLambda F E (associatedArtinRep B') w)
  rw [h]

/-- The factor of the transition at the original parameter indexed by the GL block `T`. -/
def crossFactor (lift : Option (QuadraticWeilLift F E))
    (A : ARep nonarchimedean (weilSubgroup F E) m)
    (T : ARep nonarchimedean (weilSubgroup F E) n) (z : ℂ) : ℂ :=
  gamma ψ μ (swapRep T) (conjRep lift (swapRep A)) z /
    gamma ψ μ (swapRep T) (conjRep lift (diagonalA A)) z

/-- The ratio in the opposite tensor order and with conjugation moved to `T` inverts the
factor of the transition. -/
theorem ratio_eq_inv (lift : Option (QuadraticWeilLift F E))
    (A : ARep nonarchimedean (weilSubgroup F E) m)
    (T : ARep nonarchimedean (weilSubgroup F E) n) (z : ℂ) :
    ratio lift ψ μ A T z = (crossFactor ψ μ lift A T z)⁻¹ := by
  cases lift with
  | none => exact (inv_div _ _).symm
  | some s =>
    change gamma ψ μ (s.conjugateA (swapRep T)) (diagonalA A) z /
        gamma ψ μ (s.conjugateA (swapRep T)) (swapRep A) z =
      (gamma ψ μ (swapRep T) (s.conjugateA (swapRep A)) z /
        gamma ψ μ (swapRep T) (s.conjugateA (diagonalA A)) z)⁻¹
    rw [inv_div, gamma_div ψ μ (s.conjugateA (swapRep T)) (diagonalA A) (swapRep A) rfl,
      gamma_div ψ μ (swapRep T) (s.conjugateA (diagonalA A)) (s.conjugateA (swapRep A)) rfl,
      associatedArtinRep_conjugateA, associatedArtinRep_conjugateA,
      associatedArtinRep_conjugateA,
      monodromyFactor_tensor_comm (s.conjugateL _) (associatedArtinRep (diagonalA A)),
      monodromyFactor_tensor_comm (s.conjugateL _) (associatedArtinRep (swapRep A))]
    exact congrArg₂ (· / ·)
      (congrFun (s.conjugateTensorFactor_comm.{u,u} (associatedArtinRep (diagonalA A))
        (associatedArtinRep (swapRep T))) z)
      (congrFun (s.conjugateTensorFactor_comm.{u,u} (associatedArtinRep (swapRep A))
        (associatedArtinRep (swapRep T))) z)

/-- For a tempered `T`, the pairwise quotient of Proposition 4.5.2 is the ratio in the
statement. -/
theorem pairRatio_eq_ratio (s : QuadraticWeilLift F E)
    (A : ARep nonarchimedean (weilSubgroup F E) m)
    (T : ARep nonarchimedean (weilSubgroup F E) n) (hT : TemperedA T) (z : ℂ) :
    s.pairRatio.{u,u} A T ψ μ z = ratio (some s) ψ μ A T z := by
  change _ = gamma ψ μ (s.conjugateA (swapRep T)) (diagonalA A) z /
    gamma ψ μ (s.conjugateA (swapRep T)) (swapRep A) z
  rw [s.pairRatio_eq A T ψ μ z, diagonalA_eq_swap T hT,
    gamma_div ψ μ (s.conjugateA (swapRep T)) (diagonalA A) (swapRep A) rfl,
    associatedArtinRep_conjugateA,
    monodromyFactor_tensor_comm (s.conjugateL _) (associatedArtinRep (diagonalA A)),
    monodromyFactor_tensor_comm (s.conjugateL _) (associatedArtinRep (swapRep A))]
  rfl

variable {d : Fin (m + 1) → ℕ} (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))

/-- Removing the last block from the original parameter splits off one factor. -/
theorem transition_split (lift : Option (QuadraticWeilLift F E)) (k : Fin m) (z : ℂ) :
    transition lift ψ μ X k.castSucc z =
      transition lift ψ μ (d := fun i => d i.castSucc) (fun i => X i.castSucc) k z *
        crossFactor ψ μ lift (X k.castSucc) (X (Fin.last m)) z := by
  unfold transition crossFactor
  rw [← Finset.filter_ne', Finset.prod_filter, Fin.prod_univ_castSucc, ← Finset.filter_ne',
    Finset.prod_filter]
  simp only [ne_eq, Fin.castSucc_inj, (Fin.castSucc_lt_last k).ne', not_false_eq_true,
    ↓reduceIte]

/-- Combining the first `m` blocks with the last one adds the pairs counted by
`pairOverlap`. -/
theorem sign_split (s : QuadraticWeilLift F E) {a : ℂ}
    (hpar : ∀ i, HasParity s.aData (X i).val a) :
    (-1 : ℂ) ^ (s.pairOverlap (fun i => aClassOf (X i)) finSumFinEquiv).card =
      sign (some s) X / (sign (some s) (d := fun i => d i.castSucc) (fun i => X i.castSucc) *
        sign (some s) (d := fun _ : Fin 1 => d (Fin.last m)) (fun _ => X (Fin.last m))) := by
  have hsplit := s.infinitesimalPairs_split (fun i => aClassOf (X i)) finSumFinEquiv
    (fun i => ⟨X i, rfl, hpar i⟩)
  have hm : s.infinitesimalPairs (d := fun i => d (finSumFinEquiv (Sum.inr i)))
      (fun i => aClassOf (X (finSumFinEquiv (Sum.inr i)))) =
      s.infinitesimalPairs (d := fun _ : Fin 1 => d (Fin.last m))
        (fun _ => aClassOf (X (Fin.last m))) := by
    unfold QuadraticWeilLift.infinitesimalPairs
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  change _ = (-1 : ℂ) ^ s.infinitesimalPairs (fun i => aClassOf (X i)) /
    ((-1 : ℂ) ^ s.infinitesimalPairs (d := fun i => d (finSumFinEquiv (Sum.inl i)))
      (fun i => aClassOf (X (finSumFinEquiv (Sum.inl i)))) *
      (-1 : ℂ) ^ s.infinitesimalPairs (d := fun _ : Fin 1 => d (Fin.last m))
        (fun _ => aClassOf (X (Fin.last m))))
  rw [← hm, hsplit, eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num))), pow_add, pow_add]
  ring

/-- The signed cross product for the split off the last block, as a product of pairwise
quotients against that block. -/
theorem signedCrossProduct_apply (s : QuadraticWeilLift F E) (z : ℂ) :
    s.signedCrossProduct.{u,u} ψ μ (d := d) (fun i => aClassOf (X i)) finSumFinEquiv z =
      (-1 : ℂ) ^ (s.pairOverlap (fun i => aClassOf (X i)) finSumFinEquiv).card *
        ∏ i : Fin m, s.pairRatio.{u,u} (X i.castSucc) (X (Fin.last m)) ψ μ z := by
  unfold QuadraticWeilLift.signedCrossProduct QuadraticWeilLift.crossProduct
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_one]
  rfl

/-- In the cross product for the split off the last block, every factor except the one
of the mixed block is `1` near zero, and that factor is the ratio of the statement. -/
theorem signedCrossProduct_eventuallyEq (s : QuadraticWeilLift F E) (k : Fin m)
    (htemp : ∀ i, i ≠ k.castSucc → TemperedA (X i)) :
    s.signedCrossProduct.{u,u} ψ μ (d := d) (fun i => aClassOf (X i)) finSumFinEquiv
      =ᶠ[𝓝[≠] 0] fun z =>
        (-1 : ℂ) ^ (s.pairOverlap (fun i => aClassOf (X i)) finSumFinEquiv).card *
          ratio (some s) ψ μ (X k.castSucc) (X (Fin.last m)) z := by
  have hT : TemperedA (X (Fin.last m)) := htemp _ (Fin.castSucc_lt_last k).ne'
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i : Fin m, i ≠ k →
      s.pairRatio.{u,u} (X i.castSucc) (X (Fin.last m)) ψ μ z = 1 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = k
    · exact Eventually.of_forall fun _ h => absurd hi h
    · exact (s.pairRatio_tempered _ _ ψ μ
        (htemp _ fun h => hi (Fin.castSucc_injective _ h)) hT 0).mono fun z hz _ => hz
  filter_upwards [hall] with z hz
  rw [signedCrossProduct_apply, Finset.prod_eq_single k (fun i _ hi => hz i hi) (by simp),
    pairRatio_eq_ratio ψ μ s _ _ hT z]

end MixedCross

open MixedCross

/-- AGIKMS §7.6: the gamma quotient of one mixed summand against the GL block, given the
two diagonal transitions. -/
theorem mixedCross : MixedCrossStatement.{u} := by
  intro p _ F E lift _base ψ μ m d X k a hpar htemp β βp hβ hβp P T r rp rm hX hP
  have hr : r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrp : rp ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrm : rm ≠ 0 := pow_ne_zero _ (by norm_num)
  have first : ExtendsAtZero (fun z => r / (rp * rm) * ratio lift ψ μ (X k.castSucc) T z)
      (β / (βp * rm)) := by
    obtain ⟨g₁, hg₁, hg₁0, e₁⟩ := hX
    obtain ⟨g₂, hg₂, hg₂0, e₂⟩ := hP
    have hne₁ : g₁ 0 ≠ 0 := by rw [hg₁0]; exact div_ne_zero hr hβ
    have hne₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g₂ z ≠ 0 := nhdsWithin_le_nhds
      (hg₂.continuousAt.eventually_ne (by rw [hg₂0]; exact div_ne_zero hrp hβp))
    refine ⟨fun z => r / (rp * rm) * (g₂ z / g₁ z), analyticAt_const.mul (hg₂.div hg₁ hne₁),
      ?_, ?_⟩
    · simp only [hg₁0, hg₂0]
      field_simp
    · filter_upwards [e₁, e₂, hne₂] with z h₁ h₂ h₃
      rw [ratio_eq_inv, ← h₁, ← h₂, transition_split ψ μ X lift k z]
      rw [← h₂] at h₃
      rw [div_mul_cancel_left₀ h₃]
  refine ⟨first, ?_⟩
  rintro s rfl
  obtain ⟨g, hg, hg0, eg⟩ := first
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [signedCrossProduct_eventuallyEq ψ μ X s k htemp, eg] with z h₁ h₂
  rw [h₁, ← h₂, sign_split X s hpar]

end Langlands.Endoscopy.CoTempered
