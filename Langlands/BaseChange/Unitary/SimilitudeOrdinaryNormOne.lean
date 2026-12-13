import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.Shimura.Unitary.SimilitudeSignatureReductivity

/-! # Conjugacy in the adelic norm-one similitude group -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Global Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "i" => scalarTorus D.basis s
local notation "T" => Gm (Spec (CommRingCat.of k))

/-- The real signature chart exhibits the ordinary group as a connected reductive group. -/
theorem globalSimilitude_isConnectedReductive : IsConnectedReductive G := by
  let v : NumberField.InfinitePlace k := Classical.choice inferInstance
  let τ := v.embedding_of_isReal (IsTotallyReal.isReal v)
  let : Algebra k ℝ := τ.toAlgebra
  obtain ⟨_, e, he⟩ := D.definite τ
  exact isConnectedReductive_of_signatureChart D.basis s e he

/-- Full adelic conjugacy of norm-one points can be realized by a norm-one conjugator. -/
theorem isConj_normOne_iff (x y : AdelicGroupPoints.normOneSubgroup k G) :
    IsConj x y ↔ IsConj x.val y.val := by
  refine ⟨(AdelicGroupPoints.normOneSubgroup k G).subtype.map_isConj, ?_⟩
  intro h
  have hG := globalSimilitude_isConnectedReductive D
  let : IsSimpleRing B := D.simple
  have hi := scalarTorus_isSplitComponent D.basis s D.division
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hG hi
  let := hi.finiteIndex_range_characterRestrict hG
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let c := scalarTorus_isCentral D.basis s
  have h' := (normOneProjection k G T i hinj PUnit e c).toMonoidHom.map_isConj h
  change IsConj (normOneProjection k G T i hinj PUnit e c (x : AdelicGroupPoints k G))
    (normOneProjection k G T i hinj PUnit e c (y : AdelicGroupPoints k G)) at h'
  simpa only [normOneProjection_normOne] using h'

end Langlands.BaseChange.Unitary
