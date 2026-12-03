import Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair
import Langlands.BaseChange.NormTrivialCharacterGroup
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.BaseChange.SigmaDiscreteSeriesOrbitDecompositionProof
import Langlands.BaseChange.SigmaStableSupercuspidalDescentReduction
import Langlands.BaseChange.SupercuspidalCoefficientEllipticMatching
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingReduction
import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.BaseChange.EllipticTwistRigidity
import Langlands.BaseChange.SigmaLiftCharacterIdentity.NormDeterminantCutoff

/-! # Concordant cusp forms at a twist-unstable supercuspidal place

For a prime-degree cyclic extension of characteristic-zero nonarchimedean local fields, a
norm-trivial character outside the self-twist stabilizer makes a sigma-lift supercuspidal.
Concordant cusp forms of nonzero trace for the lift also have nonzero trace downstairs
after restricting to the norm determinant subgroup.
-/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory HarmonicAnalysis JacquetLanglands Langlands.QuotientIntegration

universe u v uV uW

private theorem card_normTwistStabilizer_eq_one_of_unstable
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {E : Type v} [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {l n : ℕ} (hσ : IsCyclicAlgebra σ l) (hl : l.Prime)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V)
    (κ : Fˣ →* ℂˣ) (hκ : IsNormTrivial E κ)
    (hunstable : ¬ Nonempty (π.Equiv (twist (κ.comp GeneralLinear.determinant) π))) :
    Nat.card (normTwistStabilizer E π) = 1 := by
  rcases hl.eq_one_or_self_of_dvd _ (normTwistStabilizer_card_dvd hσ π) with h | h
  · exact h
  have hcard := card_normTrivialCharacterGroup hσ
  let : Finite (normTrivialCharacterGroup F E) := Nat.finite_of_card_ne_zero (hcard.trans_ne hl.ne_zero)
  have he : normTwistStabilizer E π = normTrivialCharacterGroup F E :=
    Subgroup.eq_of_le_of_card_ge (fun _ hx => hx.1) (hcard.trans h.symm).le
  have hmem : κ ∈ normTwistStabilizer E π := by
    rw [he]
    exact hκ
  exact (hunstable hmem.2).elim

private theorem isSupercuspidal_of_sigmaOrbit_length_one
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
    [ValuativeRel E] [IsNonarchimedeanLocalField E] (σ : E ≃ₐ[F] E)
    {n : ℕ} {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear n E) W)
    (k : ℕ) (hk : k = 1) (m : ℕ) (hm : 0 < m) (hrank : k * m = n)
    {Y : Type uW} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (GeneralLinear m E) Y) (hτ : IsSupercuspidal τ)
    (h : Nonempty (ρ.Equiv ((sigmaOrbitProduct σ k hm τ).comp
      (reindex (R := E) (finCongr hrank)).symm.toMonoidHom))) :
    IsSupercuspidal ρ := by
  subst k
  have hmn : m = n := (Nat.one_mul m).symm.trans hrank
  subst m
  obtain ⟨e⟩ := h
  obtain ⟨b⟩ := sigmaOrbitProduct_one_equiv σ hm τ hτ.1.1
  let r := reindex (R := E) (finCongr (Nat.one_mul n))
  have hr : (reindex (R := E) (finCongr (Nat.one_mul n).symm)).symm = r := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [reindex_finCongr_symm_apply, reindex_finCongr_apply]
  rw [hr] at b
  have hcomp : (τ.comp r.toMonoidHom).comp r.symm.toMonoidHom = τ := by
    ext g : 1
    exact congrArg τ (r.apply_symm_apply g)
  have b' := CuspidalSupport.equivComp b r.symm.toMonoidHom
  rw [hcomp] at b'
  exact isSupercuspidal_of_equiv (e.trans b').symm hτ

section Cutoff

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
  {H : Subgroup Fˣ} (hH : IsClopen (H : Set Fˣ))

private theorem hasVanishingConstantTerms_determinant_cutoff
    (f : SchwartzBruhat (GeneralLinear n F)) (hf : HasVanishingConstantTerms (f : _ → ℂ)) :
    HasVanishingConstantTerms
      (ConcordanceLocalization.cutoff (hH.preimage Matrix.GeneralLinearGroup.continuous_det) f : _ → ℂ) := by
  classical
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  intro B hB μ hμ
  obtain ⟨hint, hvan⟩ := hf B hB μ hμ
  have hcut (x y : GeneralLinear n F) :
      (fun z : B.unipotentSubgroup F => ConcordanceLocalization.cutoff
        (hH.preimage Matrix.GeneralLinearGroup.continuous_det) f (x * (z : GeneralLinear n F) * y)) =
        if GeneralLinear.determinant (x * y) ∈ H then
          (fun z : B.unipotentSubgroup F => f (x * (z : GeneralLinear n F) * y)) else 0 := by
    funext z
    rw [ConcordanceLocalization.cutoff_apply, Set.mem_preimage, map_mul, map_mul,
      B.determinant_eq_one_of_mem_unipotentSubgroup z.2, mul_one, ← map_mul]
    by_cases h : determinant (x * y) ∈ H
    · have h' : Matrix.GeneralLinearGroup.det (x * y) ∈ (H : Set Fˣ) := h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : Matrix.GeneralLinearGroup.det (x * y) ∉ (H : Set Fˣ) := h
      rw [ite_eq_right h, ite_eq_right h']
      rfl
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [hcut]
    split
    · exact hint x y
    · exact integrable_zero _ _ _
  · change ∫ z : B.unipotentSubgroup F, ConcordanceLocalization.cutoff
        (hH.preimage Matrix.GeneralLinearGroup.continuous_det) f (x * (z : GeneralLinear n F) * y) ∂μ = 0
    rw [hcut]
    split
    · exact hvan x y
    · exact integral_zero _ _

end Cutoff

/-- The discrete-series sigma-lift, its self-pair factor identity, and the cuspidal sigma-lift
converse imply the detecting cusp test construction for a prime-degree cyclic extension of
characteristic-zero nonarchimedean local fields with the finite-dimensional module topology.
An irreducible, essentially square-integrable supercuspidal lower representation of positive
rank with a norm-trivial character outside its twist stabilizer admits concordant cusp forms
for the supplied Borel Haar measures. The lower test has nonzero trace and is supported on
norm determinants. -/
def SupercuspidalUnstableCuspTestsStatement : Prop :=
  DiscreteSeriesSigmaLiftStatement.{u, v, uV, uW} →
  SigmaLiftSelfPairLFactorStatement.{u, v, uV, uW} →
  CuspidalSigmaLiftExistenceStatement.{u, v, uV, uW} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ),
    (hσ : IsCyclicAlgebra σ l) → l.Prime → 0 < n →
    haveI : Module.Finite F E := hσ.1
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : GeneralLinear.IsSupercuspidal π),
      π.IsIrreducible → IsEssentiallySquareIntegrable π →
    ∀ (κ : Fˣ →* ℂˣ), IsNormTrivial E κ →
      ¬ Nonempty (π.Equiv (twist (κ.comp GeneralLinear.determinant) π)) →
    ∀ (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear n E)) [μE.IsHaarMeasure],
      ∃ (f : SchwartzBruhat (GeneralLinear n F)) (φ : SchwartzBruhat (GeneralLinear n E)),
        HasVanishingConstantTerms (f : GeneralLinear n F → ℂ) ∧
        HasVanishingConstantTerms (φ : GeneralLinear n E → ℂ) ∧
        AreConcordant σ l μF μE φ f ∧
        (∀ g : GeneralLinear n F, f g ≠ 0 →
          GeneralLinear.determinant g ∈ (Units.map (Algebra.norm F : E →* F)).range) ∧
        Character.distribution μF π hπ.1 f ≠ 0

set_option maxHeartbeats 2600000 in
/-- Use the orbit description with stabilizer order one, then retain only norm determinants
in the lower cusp form. The cut-off keeps all the orbital integrals in the matching identity. -/
theorem supercuspidalUnstableCuspTests : SupercuspidalUnstableCuspTestsStatement.{u, v, uV, uW} := by
  classical
  intro hExist hSelf hConverse F _ _ _ _ _ E _ _ _ _ _ _ σ l n hσ hl hn
  let : Module.Finite F E := hσ.1
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let := generalLinear_t2Space_of_finite F E n
  let := generalLinear_locallyCompactSpace_of_finite F E n
  let := generalLinear_totallyDisconnectedSpace_of_finite F E n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro V _ _ π hπ hi hes κ hκ hno μF _ μE _
  have hStruct := cuspidalSigmaLiftStructure_from_selfPair hExist
    sigmaLiftUniqueness sigmaDiscreteSeriesOrbitDecomposition hSelf
  have hMatch := twistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatching
    (sigmaStableSupercuspidalDescentReduction hConverse) supercuspidalCoefficientEllipticMatching
  obtain ⟨W, _, _, ρ, hρ, A, c, hiρ, hlift, _⟩ := hExist F E σ l n hσ π hπ.1 hi hes
  have hs := card_normTwistStabilizer_eq_one_of_unstable hσ hl π κ hκ hno
  obtain ⟨_, n₁, hn₁, hrank, W₁, _, _, ρ₁, hρ₁, _, _, horbit⟩ :=
    hStruct F E σ l n hσ hn V π hπ.1 hπ hi W ρ hρ hiρ A c hlift
  have hsc : GeneralLinear.IsSupercuspidal ρ :=
    isSupercuspidal_of_sigmaOrbit_length_one σ ρ _ hs n₁ hn₁ hrank ρ₁ hρ₁ horbit
  obtain ⟨φ, f, hφ, hf, hall, hnonzero⟩ := hMatch F E σ l n hσ hn ρ hsc hiρ A μF μE
  let H := (Units.map (Algebra.norm F : E →* F)).range
  have hH : IsClopen (H : Set Fˣ) :=
    ⟨H.isClosed_of_isOpen hσ.normRange_isOpen_finiteIndex.1, hσ.normRange_isOpen_finiteIndex.1⟩
  have hdet : Continuous (GeneralLinear.determinant : GeneralLinear n F → Fˣ) :=
    Matrix.GeneralLinearGroup.continuous_det
  let f' := ConcordanceLocalization.cutoff (hH.preimage hdet) f
  have hsupp (g : GeneralLinear n F) (hg : f' g ≠ 0) : GeneralLinear.determinant g ∈ H := by
    have hm : g ∈ Function.support (ConcordanceLocalization.cutoff (hH.preimage hdet) f) := hg
    rw [ConcordanceLocalization.support_cutoff] at hm
    exact hm.2
  have hmatch : AreConcordant σ l μF μE φ f' :=
    ConcordanceLocalization.concordant_cutoff_ordinary hall hdet (fun x g => by
      simp [mul_comm]) hH
      (fun δ _ ha => ⟨GeneralLinear.determinant δ, ha.norm_determinant_units_eq hσ⟩)
  refine ⟨f', φ, hasVanishingConstantTerms_determinant_cutoff hH f hf, hφ, hmatch, hsupp, ?_⟩
  intro hz
  exact hnonzero ((hlift.2 μF μE φ f' hmatch).trans (by rw [hz, mul_zero]))

end Langlands.BaseChange
