import Langlands.BaseChange.SigmaLiftFibreStatement
import Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement
import Langlands.BaseChange.EllipticTwistRigidity
import Langlands.BaseChange.EllipticNormCriterion
import Langlands.BaseChange.RegularTransfer
import Langlands.BaseChange.CommonShintaniLiftNonvanishing
import Langlands.Representation.Whittaker.MirabolicPairingRigidityElementary

/-! # The σ-lift fibre statement from finite elliptic trace separation -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory

universe u v uV uV' uW

/-- In rank zero, any two irreducible representations of the trivial group `GL_0(F)` are
equivalent, so the trivial character realizes the fibre. -/
theorem sigmaLiftFibre_rankZero {F : Type u} [Field F]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
    (π : Representation ℂ (GeneralLinear 0 F) V) (π' : Representation ℂ (GeneralLinear 0 F) V')
    (hi : π.IsIrreducible) (hi' : π'.IsIrreducible) :
    Nonempty (π'.Equiv (twist ((1 : Fˣ →* ℂˣ).comp GeneralLinear.determinant) π)) := by
  obtain ⟨e⟩ := Whittaker.MirabolicRigidity.nonempty_linearEquiv_of_subsingleton π hi
  obtain ⟨e'⟩ := Whittaker.MirabolicRigidity.nonempty_linearEquiv_of_subsingleton π' hi'
  exact ⟨Whittaker.MirabolicRigidity.equivOfSubsingleton _ _ (e'.trans e.symm)⟩

/-- The implication from finite elliptic trace separation, at the carrier universes used by
`ellipticTwistRigidity_of_separation`, to the fibre statement for σ-lifts of essentially
square-integrable representations. -/
def SigmaLiftFibreReductionStatement.{u₁, v₁, uV₁, uV'₁, uW₁} : Prop :=
  EllipticDiscreteTraceSeparationStatement.{u₁, u₁, max uV₁ uV'₁, uV'₁} →
    SigmaLiftFibreStatement.{u₁, v₁, uV₁, uV'₁, uW₁}

/-- The elliptic norm criterion, regular transfer and Schur's lemma give proportional traces
on the regular elliptic tests with norm determinants. Finite elliptic trace separation, through
`ellipticTwistRigidity_of_separation`, then detects a determinant twist trivial on norms. -/
theorem sigmaLiftFibre_of_ellipticTraceSeparation :
    SigmaLiftFibreReductionStatement.{u, v, uV, uV', uW} := by
  intro hSep F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  have : Module.Finite F E := hE.1
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := generalLinear_t2Space_of_finite F E n
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_totallyDisconnectedSpace_of_finite F E n
  intro V _ _ V' _ _ W _ _ π hπ π' hπ' τ hτ hi hi' hτi hsq hsq' A A' c c' hLift hLift'
  by_cases hn : n = 0
  · subst n
    exact ⟨1, fun _ => rfl, sigmaLiftFibre_rankZero π π' hi hi'⟩
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  have _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  let μF : Measure (GeneralLinear n F) := Measure.haar
  let μE : Measure (GeneralLinear n E) := Measure.haar
  have : μF.IsHaarMeasure := by dsimp [μF]; infer_instance
  have : μE.IsHaarMeasure := by dsimp [μE]; infer_instance
  let H := (Units.map (Algebra.norm F : E →* F)).range
  obtain ⟨hH, hHfin⟩ := IsCyclicAlgebra.normRange_isOpen_finiteIndex hE
  let : H.FiniteIndex := hHfin
  obtain ⟨s, _, hA⟩ := A.exists_smul_toLinearMap A' hτ hτi
  let a : ℂ := s * c / c'
  suffices h : ∃ κ : Fˣ →* ℂˣ, (∀ x ∈ H, κ x = 1) ∧
      Nonempty (π'.Equiv (twist (κ.comp GeneralLinear.determinant) π)) by
    obtain ⟨κ, hκ, he⟩ := h
    exact ⟨κ, fun x => hκ _ ⟨x, rfl⟩, he⟩
  refine (ellipticTwistRigidity_of_separation hSep F n (Nat.pos_of_ne_zero hn) H hH μF
    π hπ π' hπ' hi hi' hsq hsq' a ?_).2
  intro f hf hdet
  have hoff : VanishesOffNorms σ l μF f := vanishesOffNorms_of_isNorm_support hE μF
    (fun g hg => (ellipticNormCriterion F E σ l n hE g (hf g hg)).mpr (hdet g hg))
  obtain ⟨φ, _, hmatch⟩ :=
    (regularTransfer F E σ l n hE μF μE).2 f hf.isRegularSupported hoff
  have ht := hLift.2 μF μE φ f hmatch
  have ht' := hLift'.2 μF μE φ f hmatch
  rw [hA, twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul, ht] at ht'
  apply (mul_right_inj' hLift'.1).mp
  calc
    c' * Character.distribution μF π' hπ' f = s * (c * Character.distribution μF π hπ f) :=
      ht'.symm
    _ = c' * (a * Character.distribution μF π hπ f) := by
      rw [← mul_assoc, ← mul_assoc, mul_comm c' a]
      dsimp [a]
      rw [div_mul_cancel₀ _ hLift'.1]

end Langlands.BaseChange
