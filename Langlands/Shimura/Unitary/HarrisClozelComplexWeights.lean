import Langlands.Shimura.Unitary.HarrisClozelComplexAdjoint

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.Archimedean.ComplexGenericLarge Langlands.Archimedean.ComplexStandardCentralCharacter
open Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open Langlands.Global.CMConjugation Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Automorphic.ComplexPlaceParameter
open scoped Classical TensorProduct

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F] {n : ℕ}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}
local notation "CM" => Matrix (Fin n) (Fin n) ℂ

attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

private theorem upperCharacter_injective_of_antitone
    {μ ν : Fin n → ℂ} (hμ : Antitone (fun p => (μ p).re)) (hν : Antitone (fun p => (ν p).re))
    (hchar : VermaShifted.upperCharacter n μ = VermaShifted.upperCharacter n ν) : μ = ν := by
  have sorted (f : Fin n → ℂ) (hf : Antitone (fun p => (f p).re)) :
      (List.ofFn fun p => f p + rho n p).Pairwise (fun a b => b.re < a.re) := by
    apply List.pairwise_ofFn.mpr
    intro p q hpq
    simp only [Complex.add_re]
    apply add_lt_add_of_le_of_lt (hf hpq.le)
    have hd : rho n p - rho n q = (q.val : ℂ) - (p.val : ℂ) := by unfold rho; ring
    have hr := congrArg Complex.re hd
    simp only [Complex.sub_re, Complex.natCast_re] at hr
    have hlt : (p.val : ℝ) < q.val := by exact_mod_cast hpq
    linarith
  let _ : Std.Antisymm (fun a b : ℂ => b.re < a.re) :=
    ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  have hp := (VermaShifted.upperCharacter_eq_iff n μ ν).mp hchar
  have hl := List.Perm.eq_of_pairwise' (sorted μ hμ) (sorted ν hν) hp
  exact funext fun p => add_right_cancel (congrFun (List.ofFn_injective hl) p)

private theorem weight_symmetry {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (D : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V)
    (a : Bool → Fin n → ℤ) (ha : ∀ b, StrictAnti (a b))
    (hc : ∀ b z, UniversalEnvelopingAlgebra.lift ℂ D (centralElement b z) =
      VermaShifted.upperCharacter n (fun i => (a b i : ℂ)) z • 1)
    (J : V ≃ₗ[ℂ] V)
    (hJ : ∀ Y x, J (D Y x) = D (twistHarris 1 (one_mul _) Y) (J x))
    (b : Bool) (i : Fin n) : a b i = -a (!b) i.rev := by
  have he : VermaShifted.upperCharacter n (fun j => (a b j : ℂ)) =
      VermaShifted.upperCharacter n (fun j => -(a (!b) j.rev : ℂ)) := by
    apply AlgHom.ext
    intro z
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hn : J x ≠ 0 := fun h => hx (J.injective (h.trans J.map_zero.symm))
    apply smul_left_injective ℂ hn
    have hh := envelopingAction_intertwine D (D.comp (twistHarris 1 (one_mul _)))
      J.toLinearMap hJ (centralElement b z).val x
    unfold Langlands.Archimedean.envelopingAction at hh
    rw [hc, lift_twistHarris_centralElement D a hc, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul] at hh
    exact hh
  have he' := upperCharacter_injective_of_antitone (n := n) (μ := fun j => (a b j : ℂ))
    (ν := fun j => -(a (!b) j.rev : ℂ))
    (by intro j k hj; simp only [Complex.intCast_re]; exact_mod_cast (ha b).antitone hj)
    (by intro j k hj; simp only [Complex.neg_re, Complex.intCast_re, neg_le_neg_iff]
        exact_mod_cast (ha (!b)).antitone (Fin.rev_le_rev.mpr hj)) he
  exact_mod_cast congrFun he' i

omit [IsCMField F] in
private theorem pair_block (S : OperatorRealization F n)
    {wt : EmbeddingIndex F → Fin n → ℤ} {χ : EnvelopingCenter F n →ₐ[ℂ] ℂ}
    (hχ : IsHighestWeightCharacter F n (fun j i => (wt j i : ℂ)) χ)
    (hS : S.HasInfinitesimalCharacter χ) (v : CP) (b : Bool) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (complexPairAction S v) (centralElement b z) =
      VermaShifted.upperCharacter n (fun i => (complexPlaceWeight wt v b i : ℂ)) z • 1 := by
  have h : (complexPairAction S v).comp (lieEquiv n).toLieHom = S.complexPlaceLieAction v :=
    LieHom.ext (complexPairAction_apply S v)
  let u := blockEnveloping n (factorIndex b) z.val
  change UniversalEnvelopingAlgebra.lift ℂ (complexPairAction S v) (envEquiv u) = _
  rw [← lift_comp_lieEquiv, h]
  exact LinearMap.ext (complexPlaceWeight_block S hχ hS v b z)

variable [CompactSpace (AdeleQuotient F)] {r : ℕ}

/-- The local coefficient weight dual to the chosen coordinate. -/
def complexCoefficientAt (wt : EmbeddingIndex F → Fin n → ℤ) (v : CP) (b : Bool) : Fin n → ℤ :=
  fun i => -complexPlaceWeight wt v b i.rev

omit [CompactSpace (AdeleQuotient F)] [IsTotallyComplex F] [IsCMField F] [NumberField F] in
theorem complexCoefficientAt_strictAnti {wt : EmbeddingIndex F → Fin n → ℤ}
    (ha : ∀ j, StrictAnti (wt j)) (v : CP) (b : Bool) : StrictAnti (complexCoefficientAt wt v b) :=
  fun _ _ h => neg_lt_neg (ha (.inr (v, b)) (Fin.rev_lt_rev.mpr h))

/-- At a conjugate self-dual cuspidal realization, either choice of complex coordinate
gives the ordered base-change pair for the corresponding coefficient weight. -/
theorem complexPlaceWeight_baseChange (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {χ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hχ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) χ)
    (hS : S.realization.HasInfinitesimalCharacter χ) (v : CP) (b : Bool) :
    (fun c : Bool => complexPlaceWeight wt v (if c then !b else b)) =
      baseChangeWeight (complexCoefficientAt wt v b) := by
  obtain ⟨J, hJ⟩ := complexPairAction_adjoint S hs v
  have hw := weight_symmetry (complexPairAction S.realization v) (complexPlaceWeight wt v)
    (fun d => ha (.inr (v, d))) (pair_block S.realization hχ hS v) J hJ
  funext c i
  cases c
  · simp [baseChangeWeight, complexCoefficientAt]
  · simpa [baseChangeWeight, complexCoefficientAt] using hw (!b) i

end Langlands.Shimura.HarrisClozel
