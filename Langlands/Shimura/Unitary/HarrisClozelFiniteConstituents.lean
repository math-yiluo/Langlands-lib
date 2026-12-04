import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityReduction
import Langlands.Shimura.Unitary.ConjugateDivisionPlaceTransfer

/-! # Common constituents at each finite place of the Harris transfer -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CategoryTheory NumberField
open Langlands.Automorphic Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Shimura
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E] [IsCMField E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E] [CompactSpace (AdeleQuotient E)]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)] [FiniteDimensional E A]

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions E m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions E m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions E m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms E m) := Submodule.addCommGroup _
private local instance {m : ℕ} {p : Langlands.Global.FinitePlace E}
    (π : LocalRealization E m p) : AddCommGroup π.Space := Submodule.addCommGroup _

local notation "Gd" => divisionGroup (E := E) (A := A)
local notation "c" => conjFinitePlace E₀

omit [NumberField E₀] [CompactSpace (AdeleQuotient E)]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)] [FiniteDimensional E A] in
private theorem conjPlace_eq_conjFinitePlace (v : Langlands.Global.FinitePlace E) :
    Langlands.Global.Harris.conjPlace E v = c v := by
  unfold Langlands.Global.Harris.conjPlace conjFinitePlace
  rw [cmConjugation_toRingEquiv_eq_fieldConj]

set_option maxRecDepth 8192 in
/-- If the finite transfer data are given everywhere, the transfer and its
involutive pullback share a constituent at every finite place. -/
theorem commonFiniteConstituent_of_involution_equiv {r : ℕ}
    (D : CentralSimpleUnitaryData E₀ E A (r + 1))
    (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (hS : S.isoClass.IsConjugateSelfDual)
    (hP : ∀ p : Langlands.Global.FinitePlace E,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ (AdelicGroupPoints E Gd) V}
    {ρ' : Representation ℂ (AdelicGroupPoints E Gd) V'}
    (Φ : Representation.Equiv (ρ.comp (divisionAdelicInvolution D).toMonoidHom) ρ')
    (v : Langlands.Global.FinitePlace E)
    (hfin : ∀ p : Langlands.Global.FinitePlace E,
      let πp := P.localComponent p
      let w := Langlands.Global.Harris.conjPlace E v
      ∃ (Y : ModuleCat ℂ) (τp : Representation ℂ (PlaceGroupPoints E Gd (.inr p)) Y),
        τp.IsIrreducible ∧ Langlands.IsAdmissible τp ∧
        (∃ f : τp.IntertwiningMap
            (ρ.comp (AdelicGroupPoints.ofPlace E Gd (.inr p))),
          Function.Injective f) ∧
        ((p = v ∨ p = w) → IsDivisionLocalTransfer (A := A) p
          (ModuleCat.of ℂ πp.Space) πp.representation Y τp) ∧
        (p ≠ v → p ≠ w → IsSplitLocalTransfer (A := A) p
          (ModuleCat.of ℂ πp.Space) πp.representation Y τp)) :
    ∀ q : Langlands.Global.FinitePlace E,
      ∃ (Z : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints E Gd (.inr q)) Z),
        IsFiniteConstituent ρ' q Z τ ∧ IsFiniteConstituent ρ q Z τ := by
  have hclosed (p : Langlands.Global.FinitePlace E)
      (hp : p = v ∨ p = Langlands.Global.Harris.conjPlace E v) :
      c p = v ∨ c p = Langlands.Global.Harris.conjPlace E v := by
    rcases hp with h | h
    · exact Or.inr ((congrArg c h).trans (conjPlace_eq_conjFinitePlace (E₀ := E₀) v).symm)
    · rw [conjPlace_eq_conjFinitePlace (E₀ := E₀)] at h
      exact Or.inl ((congrArg c h).trans (conjFinitePlace_conjFinitePlace v))
  have key (p : Langlands.Global.FinitePlace E) :
      ∃ (Z : ModuleCat.{0} ℂ)
        (τ : Representation ℂ (PlaceGroupPoints E Gd (.inr (c p))) Z),
        IsFiniteConstituent ρ' (c p) Z τ ∧ IsFiniteConstituent ρ (c p) Z τ := by
    obtain ⟨Xp, τp, hip, hap, hfp, hdp, hsp⟩ := hfin p
    obtain ⟨Xq, τq, hiq, haq, hfq, hdq, hsq⟩ := hfin (c p)
    have hτp : IsFiniteConstituent ρ p Xp τp := ⟨hip, hap, hfp⟩
    have hτq : IsFiniteConstituent ρ (c p) Xq τq := ⟨hiq, haq, hfq⟩
    refine ⟨Xq, τq, ?_, hτq⟩
    by_cases hp : p = v ∨ p = Langlands.Global.Harris.conjPlace E v
    · have hπ := nonempty_equiv_localComponent_cmConjugation (E₀ := E₀) S P hS hP p
      obtain ⟨ψ⟩ := nonempty_equiv_comp_divisionLocalInvolution_of_divisionTransfer D p
        _ _ τp τq (hdp hp) (hdq (hclosed p hp)) hπ
      exact isFiniteConstituent_of_equiv_comp (divisionAdelicInvolution D) Φ
        (divisionLocalInvolution D p) (divisionAdelicInvolution_ofPlace D p) ψ hτp hiq haq
    · have hq : ¬ (c p = v ∨ c p = Langlands.Global.Harris.conjPlace E v) := by
        intro h
        have h' := hclosed (c p) h
        rw [conjFinitePlace_conjFinitePlace] at h'
        exact hp h'
      exact isFiniteConstituent_conjFinitePlace_of_equiv D S P hS hP Φ p
        hτp (hsp (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h)))
        hτq (hsq (fun h => hq (Or.inl h)) (fun h => hq (Or.inr h)))
  intro q
  have h := key (c q)
  rw [conjFinitePlace_conjFinitePlace] at h
  exact h

end Langlands.Shimura.HarrisClozel
