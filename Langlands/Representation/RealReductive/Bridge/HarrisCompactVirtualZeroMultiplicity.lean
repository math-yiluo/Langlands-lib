import Langlands.Representation.RealReductive.Bridge.HarrisCompactFamilyOfEmbeddings
import Langlands.Representation.RealReductive.Bridge.HarrisRealizationTransfer
import Langlands.Representation.RealReductive.Bridge.KTypeMultiplicityTransport

/-! # Virtual compact relations of Harris families from multiplicities -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal SimilitudeAmbient Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact R

/-- The Hilbert representation of a Harris representation with a central character is
admissible for the maximal compact subgroup `K` of `harrisSimilitude D C` (clause (i) of the
similitude bridge, applied to the restriction of the central character to the split
component). -/
theorem RealRepresentation.isAdmissibleLC_of_hasCentralCharacter
    (Z : RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hχ : KottwitzReal.HasCentralCharacter σ Z.linearAction χ) :
    letI : Module.Finite ℚ A := D.finite_rat
    IsAdmissibleLC (harrisHilbertRepresentation D C Z).action K := by
  let : Module.Finite ℚ A := D.finite_rat
  have hsplit : ∃ chi : (R).splitComponent →* ℂˣ,
      ∀ (a : (R).splitComponent) (x : (harrisHilbertRepresentation D C Z).Space),
        (harrisHilbertRepresentation D C Z).action a x = (chi a : ℂ) • x :=
    ⟨splitCharacterOfCenter D C χ, fun a x =>
      hχ ⟨a.val, harrisSimilitude_splitComponent_le_center D C a.2⟩ x⟩
  exact (HilbertRepresentation.isAdmissibleLC_iff _ K).mpr
    ((harrisSimilitudeRepresentationBridge.{u,v,w,h,h} D C).1 _ hsplit Z.admissible)

/-- **Virtual compact relations from multiplicities**, given the multiplicity statement for
`harrisSimilitude D C`: if a finite family `Z` of Harris representations with one central
character and integer coefficients `c` satisfies `∑ i, c i * m_τ(Z i) = 0` for the
multiplicity `m_τ` of every irreducible compact type `τ` of `K` in the Harish-Chandra spaces,
then the sums of finite parts of the positive and of the negative terms are `K∞`-equivalent. -/
theorem harrisCompactVirtualZero_of_finrank
    (hS : letI : Module.Finite ℚ A := D.finite_rat
      KTypeMultiplicityStatement.{w,w,h} R)
    {ι : Type} [Fintype ι] (Z : ι → RealRepresentation.{u,v,w,h} D C) (c : ι → ℤ)
    {χ : Subgroup.center G →* ℂˣ}
    (hZ : ∀ i, KottwitzReal.HasCentralCharacter σ (Z i).linearAction χ)
    (hmult : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
        Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom.comp τ) →
        ∑ i, c i * (Module.finrank ℂ (gkIntertwiners
          (harishChandraKAction R (harrisHilbertRepresentation D C (Z i)).toFrechet) d τ) : ℤ) =
          0) :
    HarrisCompactVirtualZero D C Z c := by
  let : Module.Finite ℚ A := D.finite_rat
  let M : RealRepresentation.{u,v,w,h} D C → GKModule.{w,w,h} R := fun Y =>
    GKModule.ofRepresentation (harrisHilbertRepresentation D C Y).toFrechet
      (harishChandraKAction R _) (harishChandraLieAction R _)
      (isHarishChandraModuleOf_harishChandra R _)
  have hadm : ∀ i, (M (Z i)).IsAdmissible := fun i d τ hτ =>
    finiteDimensional_gkIntertwiners R _
      (RealRepresentation.isAdmissibleLC_of_hasCentralCharacter D C (Z i) (hZ i))
      (fun _ _ => rfl) d τ hτ
  obtain ⟨e, he⟩ := exists_compactEquiv_pi_of_finrank hS
    (fun x : Σ i, Fin (c i).toNat => M (Z x.1)) (fun x : Σ i, Fin (-c i).toNat => M (Z x.1))
    (fun x => hadm x.1) (fun x => hadm x.1) fun d τ hτ hirr => by
      let m : ι → ℤ := fun i => (Module.finrank ℂ (gkIntertwiners
        (harishChandraKAction R (harrisHilbertRepresentation D C (Z i)).toFrechet) d τ) : ℤ)
      have hm : ∑ i, c i * m i = 0 := hmult d τ hτ hirr
      change ∑ x : Σ i, Fin (c i).toNat, m x.1 = ∑ x : Σ i, Fin (-c i).toNat, m x.1
      simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_mul, Int.toNat_sub_toNat_neg]
  let fQ := harrisFinitePartEquiv D C (fun x : Σ i, Fin (c i).toNat => Z x.1) fun x => hZ x.1
  let fQ' := harrisFinitePartEquiv D C (fun x : Σ i, Fin (-c i).toNat => Z x.1) fun x => hZ x.1
  refine harrisCompactVirtualZero_of_maximalCompact D C (harrisSimilitudeGroupBridge D C) Z c hZ
    (fQ ≪≫ₗ e ≪≫ₗ fQ'.symm) fun k hk v => ?_
  funext y
  apply Subtype.ext
  have h1 : fQ (fun x => (Z x.1).compactAction k (v x)) =
      fun x => harishChandraKAction R (harrisHilbertRepresentation D C (Z x.1)).toFrechet
        ⟨k, hk⟩ (fQ v x) :=
    funext fun x => Subtype.ext rfl
  refine (congrArg (fun w => (e w y).1) h1).trans ?_
  exact congrArg Subtype.val (congrFun (he ⟨k, hk⟩ (fQ v)) y)

end Langlands.RealReductive.Bridge
