import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicConstantTermSplitFinitenessReduction
import Langlands.Global.AdelicInducedConvolutionSquareIntegrability
import Langlands.Global.AdelicSquareIntegrableInducedSubmodule
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre
  Langlands.Global.InducedInnerProductIntegrable
open Langlands.Global.InducedInnerProductSesquilinear
  (normWeight normWeight_splitComponent_mul normWeight_rational_mul)

variable {F : Type} [Field F] [NumberField F]
  {G P U M : GroupScheme (Spec (CommRingCat.of F))}
  (p : P ⟶ G) (iU : U ⟶ P) (l : M ⟶ P)
local notation "H" => AdelicGroupPoints F G
local notation "D" => AdelicGroupPoints F M
local notation "D₁" => normOneSubgroup F M
local notation "j" => fun a => map F P G p (map F M P l a)

/-- Left translation of scalar inducing functions by a norm-one Levi element. -/
def leviShift (a : D₁) : Module.End ℂ (H → ℂ) where
  toFun φ g := φ ((j) a * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leviShift_apply (a : D₁) (φ : H → ℂ) (g : H) :
    leviShift p l a φ g = φ ((j) a * g) := rfl

variable [IsAffine G.X.left] {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hs : SmoothOfRelativeDimension d G.X.hom) (hc : AdelicDifferentialCommutator F G hs)
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "Aut" => IsAutomorphicFunctionOn F G hs hc (parabolicQuotientSubgroup F p iU l)
  (Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K) rho

/-- For an abelian Levi, norm-one translations preserve the parabolic quotient. -/
theorem leviShift_automorphic (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hcomm : ∀ a b : D, a * b = b * a)
    {φ : H → ℂ} (hφ : Aut φ) (a : D₁) : Aut (leviShift p l a φ) := by
  let x := (j) a
  refine ⟨?_, (IsAutomorphicFunctionOn.leftTranslate hc hφ x).2⟩
  apply IsLeftInvariantUnder.sup
  · intro u hu g
    have h : x * u * x⁻¹ ∈ parabolicUnipotentImage F p iU :=
      conj_mem_adelicPoints_range p iU hU.1.isNormal (map F M P l a) hu
    change φ (x * (u * g)) = φ (x * g)
    rw [show x * (u * g) = (x * u * x⁻¹) * (x * g) by group]
    exact hφ.1 _ (Subgroup.mem_sup_left h) _
  · rintro _ ⟨m, rfl⟩ g
    have h : x * map F M G (l ≫ p) (rational F M m) = map F M G (l ≫ p) (rational F M m) * x := by
      change (j) a * _ = _ * (j) a
      dsimp only
      rw [← map_comp_apply l p, ← map_mul, ← map_mul, hcomm]
    change φ (x * (map F M G (l ≫ p) (rational F M m) * g)) = φ (x * g)
    rw [← mul_assoc, h, mul_assoc]
    exact hφ.1 _ (Subgroup.mem_sup_right ⟨m, rfl⟩) _

variable [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]

/-- Harish-Chandra finiteness applies simultaneously to the entire norm-one
Levi orbit. -/
theorem leviShift_finite [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (hp : IsParabolicSubgroup p) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hl : IsRationalLeviSubgroup l) (hcomm : ∀ a b : D, a * b = b * a) (hK : IsMaximalCompactSubgroup F G K)
    (hi : IsIwasawaCompact p K) (hr : IsClosedSubgroup rho) {φ : H → ℂ} (hφ : Aut φ) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun a : D₁ => leviShift p l a φ)) := by
  obtain ⟨I, hI, hann⟩ := hφ.2.2.2.1
  obtain ⟨L, hL, hfix⟩ := hφ.2.1.2.2
  obtain ⟨E, hE, he⟩ := exists_finiteDimensional_profile hφ.2.2.1
  have hfin := parabolicHarishChandraFiniteness F G P M U p iU l hG hp hU hl
    (hl.isIso_subgroupMultiplication_of_radical hU) K hK hi rho hs hc hr I hI L hL E hE
  suffices h : ∀ X : Set (H → ℂ), FiniteDimensional ℂ (Submodule.span ℂ X) →
      range (fun a : D₁ => leviShift p l a φ) ⊆ X →
      FiniteDimensional ℂ (Submodule.span ℂ (range fun a : D₁ => leviShift p l a φ)) by
    refine h _ hfin ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨leviShift_automorphic p iU l rho hs hc hU hcomm hφ a, ?_, ?_, ?_⟩
    · intro b hb g
      dsimp only
      rw [leviShift_apply, ← mul_assoc, hfix b hb, leviShift_apply]
    · exact fun z hz b h => centerAction_leftTranslate_eq_zero hc hφ.2.1.2.1 z (hann z hz) ((j) a) b h
    · intro g
      simpa only [leviShift_apply, mul_assoc] using he ((j) a * g)
  exact fun _ _ h => Submodule.finiteDimensional_of_le (Submodule.span_mono h)

variable [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

omit [IsClosedImmersion p.hom.hom.left] in
/-- Translation acts by a measure preserving change of the Levi coordinate. -/
theorem leviShift_squareIntegrable (hKc : IsCompact (K : Set H)) (hM : IsConnectedReductive M)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hcomm : ∀ a b : D, a * b = b * a)
    {φ : H → ℂ} (hφ : IsSquareIntegrableInducedForm K hKc rho hs hc p iU l φ) (a : D₁) :
    IsSquareIntegrableInducedForm K hKc rho hs hc p iU l (leviShift p l a φ) := by
  have hmul (b : D) (g : H) : leviShift p l a φ ((j) b * g) = φ ((j) (b * a) * g) := by
    rw [leviShift_apply, hcomm b a]
    simp only [map_mul, mul_assoc]
  refine ⟨leviShift_automorphic p iU l rho hs hc hU hcomm hφ.1 a, ?_, ?_⟩
  · intro b hb g
    rw [hmul]
    simp only [map_mul, mul_assoc, leviShift_apply]
    exact hφ.2.1 b hb _
  let Γ := canonicalRationalSubgroup F M
  let mk := compactHaarProbability F G K hKc
  let mm := canonicalMeasure F M
  let : IsFiniteMeasure mm := connectedReductiveQuotientFiniteVolume F M hM _ _
    (isSplitComponent_canonicalRestrictionComponent F M)
  let : IsProbabilityMeasure mk := compactHaarProbability_isProbabilityMeasure F G K hKc
  have htrans : MeasurePreserving
      (Prod.map (id : K → K) (LeftCosetSpace.rightTranslate Γ (a : D)))
      (mk.prod mm) (mk.prod mm) :=
    (MeasurePreserving.id mk).prod (canonicalMeasure_rightInvariant F M centralSplitTorusCharacter hM _)
  refine (htrans.integrable_comp_of_integrable hφ.2.2).congr (Eventually.of_forall ?_)
  rintro ⟨k, m⟩
  have hW := LeftCosetSpace.invariant_sup (RestrictionSplitCentre.canonicalSubgroup F M)
    (Δ := rationalSubgroup F M) (normWeight p l φ k)
    (fun x hx m => normWeight_splitComponent_mul hφ.2.1 hx k m)
    (fun x hx m => normWeight_rational_mul (fun b hb => hφ.1.1 b (Subgroup.mem_sup_right hb)) hx k m)
  change normWeight p l φ k (LeftCosetSpace.rightTranslate Γ (a : D) m).out =
    normWeight p l (leviShift p l a φ) k m.out
  have hmk : LeftCosetSpace.mk Γ m.out = m := Quotient.out_eq m
  conv_lhs => rw [← hmk, LeftCosetSpace.rightTranslate_mk]
  rw [LeftCosetSpace.out_mk_of_invariant Γ (normWeight p l φ k) hW, normWeight, normWeight,
    parameterPower_map_mul_right _ l a.property m.out, hmul]

end Langlands.KazhdanPatterson.RankTwoMoments
