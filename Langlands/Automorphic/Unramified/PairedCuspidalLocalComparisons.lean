import Langlands.Automorphic.Unramified.IsobaricPairedCuspidalPresentations
import Langlands.Automorphic.Unramified.SupercuspidalConstituentPairGamma
import Langlands.Automorphic.HeckeDeterminantTwistSupercuspidalProof
import Langlands.Automorphic.CuspidalContragredientLocalCompatibilityProof
import Langlands.Automorphic.CuspidalUnitaryLocalUnitarityProof
import Langlands.Automorphic.DeterminantTwistAdmissibility
import Langlands.Automorphic.OperatorDeterminantUnitary
import Langlands.Representation.Category.Twist
import Langlands.Representation.Classification.SupercuspidalContragredientProof

/-! # Finite constituent labels in the local gamma count -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uF uP uI

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.CuspidalPairFunctionalEquation Langlands.Global.FunctionalEquationComparison
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped Classical

variable {F : Type uF} [Field F] [NumberField F] {v : FinitePlace F}

local instance localPairRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance localPairContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance localPairSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance localPairFormAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance localPairComponentAddCommGroup {n : ℕ} (X : LocalRealization F n v) :
    AddCommGroup X.Space := Submodule.addCommGroup _

/-- The determinant twist on the rank-tagged smooth classes at one finite place. -/
def twistLocalConstituent (v : FinitePlace F) (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)
    (c : FiniteLocalConstituentClass v) : FiniteLocalConstituentClass v :=
  ⟨c.1, c.2.twist (χ.finiteLocalDeterminant (c.1 + 1) v).toMonoidHom
    (χ.finiteLocalDeterminant_isOpen_ker (c.1 + 1) hχ v)⟩

@[simp] theorem twistLocalConstituent_one (v : FinitePlace F) (h : (1 : HeckeCharacter F).HasFiniteOrder)
    (c : FiniteLocalConstituentClass v) : twistLocalConstituent v 1 h c = c := by
  rcases c with ⟨r, c⟩
  have he : (((1 : HeckeCharacter F).finiteLocalDeterminant (r + 1) v).toMonoidHom) = 1 := by
    ext x
    rfl
  simp only [twistLocalConstituent, he, SmoothRep.IsoClass.twist_one]

private theorem isSupercuspidal_iff_padicObject {r : ℕ}
    (A : LocalRealization F (r + 1) v) (hi : A.IsIrreducible) (ha : A.IsAdmissible) :
    A.IsSupercuspidal ↔
      letI := (padicField v).canonicalTopologicalData.topology
      GeneralLinear.IsSupercuspidal (A.padicObject hi ha).obj.representation :=
  A.isSupercuspidal_iff_representation.trans ((and_iff_right hi).trans (iff_of_eq (congrArg
    (fun t : TopologicalSpace (FiniteCompletion F v) =>
      @GeneralLinear.IsSupercuspidal (FiniteCompletion F v) _ t (r + 1) _ _ _ A.representation)
    (completion_topology_eq v))))

namespace PairedCuspidalPresentation

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}

/-- The smooth class of the original component of the paired presentation. -/
def localLabel (X : PairedCuspidalPresentation.{uF, uP} F r) (v : FinitePlace F) :
    FiniteLocalConstituentClass v := ⟨r, X.T.isoClass.finiteLocalClass v⟩

private theorem localLabel_eq_component (X : PairedCuspidalPresentation.{uF, uP} F r)
    (v : FinitePlace F) : X.localLabel v = ⟨r, (X.P.localComponent v).isoClass⟩ :=
  congrArg (Sigma.mk r) (CuspidalOperatorRealization.finiteLocalClass_isoClass X.T X.P v (X.hP v).1)

/-- The local label of the actual twisted first component is the twist of the original label. -/
theorem localLabel_heckeDeterminantTwist (X : PairedCuspidalPresentation.{uF, uP} F r)
    (v : FinitePlace F) (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder) :
    (⟨r, ((X.P.heckeDeterminantTwist χ).localComponent v).isoClass⟩ : FiniteLocalConstituentClass v) =
      twistLocalConstituent v χ hχ (X.localLabel v) := by
  rw [X.localLabel_eq_component v]
  apply congrArg (Sigma.mk r)
  rw [X.P.heckeDeterminantTwist_localComponent_isoClass χ v]
  change ((X.P.localComponent v).heckeDeterminantTwist χ).isoClass =
    SmoothRep.IsoClass.twist (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom
      (χ.finiteLocalDeterminant_isOpen_ker (r + 1) hχ v) (X.P.localComponent v).isoClass
  simp only [LocalRealization.isoClass, SmoothRep.IsoClass.twist_isoClass]
  rw [SmoothRep.isoClass_eq_iff]
  exact ⟨SmoothRep.mkIso ((X.P.localComponent v).heckeDeterminantTwistRepresentationEquiv χ).symm⟩

/-- The finite local multiset of a family is obtained by mapping the local labels of
its pairs of presentations over the full index set. -/
theorem localConstituentsAt_classData {I : Type uI} [Fintype I] {rank : I → ℕ}
    (X : (i : I) → PairedCuspidalPresentation.{uF, uP} F (rank i)) (v : FinitePlace F) :
    (classData X).localConstituentsAt v = Finset.univ.val.map fun i => (X i).localLabel v :=
  Multiset.map_map _ _ _

private theorem dualComponent_supercuspidal (Y : PairedCuspidalPresentation.{uF, uP} F t)
    (v : FinitePlace F) (hY : (Y.P.localComponent v).IsSupercuspidal) :
    (Y.Pd.localComponent v).IsSupercuspidal := by
  let K := padicField v
  let T := K.canonicalTopologicalData
  let := T.topology
  let := K.canonicalGeneralLinearTopology (t + 1)
  let := K.canonicalGeneralLinearTopologicalGroup (t + 1)
  let σ := ((Y.P.localComponent v).padicObject (Y.hP v).1 (Y.hP v).2).obj
  have hσ := (isSupercuspidal_iff_padicObject (Y.P.localComponent v) (Y.hP v).1 (Y.hP v).2).mp hY
  have hd := GeneralLinear.isSupercuspidal_smoothContragredient K T (t + 1) σ σ.representation hσ
  obtain ⟨e⟩ := cuspidalContragredientLocalCompatibility F t Y.T Y.Td Y.duality
    Y.P Y.Pd v (Y.hP v).1 (Y.hP v).2 (Y.hPd v).1 (Y.hPd v).2
  exact (isSupercuspidal_iff_padicObject (Y.Pd.localComponent v) (Y.hPd v).1 (Y.hPd v).2).mpr
    ((GeneralLinear.isSupercuspidal_iff_of_equiv e).mpr hd)

private theorem unitaryCentralCharacter_twist {a : ℕ} {S : CuspidalOperatorRealization F a}
    (hS : HasUnitaryCentralCharacter S) (χ : HeckeCharacter F) (hχ : χ.IsUnitary) :
    HasUnitaryCentralCharacter (S.heckeDeterminantTwist χ) := by
  obtain ⟨ω, hω, hSω⟩ := hS
  refine ⟨χ ^ (a + 1) * ω, ?_, ?_⟩
  · intro x
    simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply,
      Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, hχ x, hω x, one_pow, mul_one]
  · change (S.realization.heckeDeterminantTwist χ).toFiniteRealization.HasCentralCharacter _
    rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
    exact S.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter χ ω hSω

set_option maxHeartbeats 800000 in
private theorem localPairGammaOrder_components (X : PairedCuspidalPresentation.{uF, uP} F r)
    (Y : PairedCuspidalPresentation.{uF, uP} F t) (v : FinitePlace F)
    (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)
    (hX : (X.P.localComponent v).IsSupercuspidal) (hY : (Y.P.localComponent v).IsSupercuspidal) :
    meromorphicOrderAt ((X.pairSetup Y.dual).localFactors χ (.inr v)).gamma 0 =
      if (⟨r, ((X.P.heckeDeterminantTwist χ).localComponent v).isoClass⟩ :
        FiniteLocalConstituentClass v) = ⟨t, (Y.P.localComponent v).isoClass⟩ then 1 else 0 := by
  have eA : ((X.pairSetup Y.dual).P.heckeDeterminantTwist χ).localComponent v =
      (X.P.heckeDeterminantTwist χ).localComponent v := rfl
  have eB : (X.pairSetup Y.dual).P'.localComponent v = Y.Pd.localComponent v := rfl
  have eB' : (X.pairSetup Y.dual).Pd'.localComponent v = Y.P.localComponent v := rfl
  have hA : (((X.pairSetup Y.dual).P.heckeDeterminantTwist χ).localComponent v).IsSupercuspidal := by
    rw [eA]
    exact heckeDeterminantTwistSupercuspidal F X.T X.P χ v hX
  have hB : ((X.pairSetup Y.dual).P'.localComponent v).IsSupercuspidal := by
    rw [eB]
    exact Y.dualComponent_supercuspidal v hY
  have hAu : IsUnitarizable
      (((X.pairSetup Y.dual).P.heckeDeterminantTwist χ).localComponent v).representation :=
    cuspidalUnitaryLocalUnitarity F r ((X.pairSetup Y.dual).T.heckeDeterminantTwist χ)
      (unitaryCentralCharacter_twist (S := (X.pairSetup Y.dual).T) X.unitary χ
        (HeckeCharacter.HasFiniteOrder.isUnitary hχ))
      ((X.pairSetup Y.dual).P.heckeDeterminantTwist χ) v hA.choose hA.choose_spec.choose
  have hBu : IsUnitarizable ((X.pairSetup Y.dual).P'.localComponent v).representation :=
    cuspidalUnitaryLocalUnitarity F t (X.pairSetup Y.dual).T' Y.dualUnitary
      (X.pairSetup Y.dual).P' v ((X.pairSetup Y.dual).h' v).1 ((X.pairSetup Y.dual).h' v).2
  rw [← eA, ← eB']
  exact AutomorphicTwistSetup.meromorphicOrderAt_zero_eq_constituent _ χ v hA hB hAu hBu

/-- The local gamma order of the first component paired with the dual of the second
counts equality between the twisted first local label and the second label. -/
theorem localPairGammaOrder (X : PairedCuspidalPresentation.{uF, uP} F r)
    (Y : PairedCuspidalPresentation.{uF, uP} F t) (v : FinitePlace F)
    (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)
    (hX : (X.P.localComponent v).IsSupercuspidal) (hY : (Y.P.localComponent v).IsSupercuspidal) :
    meromorphicOrderAt ((X.pairSetup Y.dual).localFactors χ (.inr v)).gamma 0 =
      ((if twistLocalConstituent v χ hχ (X.localLabel v) = Y.localLabel v then (1 : ℤ) else 0) :
        WithTop ℤ) := by
  rw [localPairGammaOrder_components X Y v χ hχ hX hY, X.localLabel_heckeDeterminantTwist v χ hχ,
    ← Y.localLabel_eq_component v]
  split_ifs <;> simp

end PairedCuspidalPresentation

end Langlands.Automorphic.Unramified
