import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeStatement

/-! # Connectedness of the Harris norm-one realization -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open NumberField Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- In the Harris rank range the norm-one slice is the multiplier kernel. -/
theorem normOne_eq_multiplier_ker_of_rank
    (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) :
    normOne D.rationalInvolution = (multiplier D.rationalInvolution).ker := by
  ext g
  change multiplier D.rationalInvolution g ^ 2 = 1 ↔ multiplier D.rationalInvolution g = 1
  constructor
  · intro hs
    apply Units.ext
    have hs' : (multiplier D.rationalInvolution g : ℝ) ^ 2 = 1 := congrArg Units.val hs
    rcases sq_eq_one_iff.mp hs' with h | h
    · exact h
    · have hp := D.realMultiplier_positive C hr g
      change 0 < (multiplier D.rationalInvolution g : ℝ) at hp
      linarith
  · intro h
    rw [h, one_pow]

/-- The norm-one realization satisfies the scope of the real index theorem. -/
theorem harrisNormOneScopeStatement : HarrisNormOneScopeStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let R := harrisSimilitude D C
  let hR := isInnerType_harrisSimilitude D C
  let S := harrisNormOneRealReductive D C
  change (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
    S.IsConnectedRealPoints ∧ ConnectedSpace R.zeroGroup ∧ S.zeroGroup = ⊤
  intro hr
  have : ConnectedSpace R.zeroGroup := by
    rw [show R.zeroGroup = normOne D.rationalInvolution from
      zeroGroup_eq_normOne D.rationalInvolution (D.realPositiveKottwitzHom C)]
    rw [normOne_eq_multiplier_ker_of_rank D C hr]
    exact connectedSpace_multiplier_ker D C
  refine ⟨?_, inferInstance, R.zeroGroup_zeroReductive hR⟩
  have hfull : S.toUnits.range = S.hull := by
    apply le_antisymm S.range_le
    intro a ha
    have hzero : a ∈ R.zeroHull R.integralWeightBasis.2.1 := ha
    have haR : a ∈ R.hull := hzero.1
    rw [← (harrisSimilitudeConnectedRealPoints D C).1] at haR
    obtain ⟨g, hg⟩ := haR
    change R.toUnits g = a at hg
    have hmem := ((splitComponentProduct _ _ R).2.2 hR).2
      R.integralWeightBasis.1 R.integralWeightBasis.2.1 R.integralWeightBasis.2.2
    exact ⟨⟨g, (hmem.1 g).mpr (hg ▸ hzero)⟩, hg⟩
  let toHull : R.zeroGroup → S.hull := fun g => ⟨S.toUnits g, S.toUnits_mem_hull g⟩
  have hsurj : Function.Surjective toHull := by
    intro a
    have ha : a.val ∈ S.toUnits.range := hfull.symm ▸ a.property
    obtain ⟨g, hg⟩ := ha
    exact ⟨g, Subtype.ext hg⟩
  have : ConnectedSpace S.hull :=
    hsurj.connectedSpace (S.isEmbedding.continuous.subtype_mk _)
  refine ⟨hfull, fun p _ hvanish u hu => hvanish ⟨u, hu⟩ ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

end Langlands.RealReductive.Bridge
