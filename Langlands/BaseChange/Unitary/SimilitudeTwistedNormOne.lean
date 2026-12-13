import Langlands.BaseChange.Unitary.SimilitudeTwistedStableConjugator
import Langlands.BaseChange.Unitary.SimilitudeTraceNormalizations
import Langlands.TraceFormula.WeilPositivePointTwist
import Langlands.Global.AdelicGroupRationalTopology

/-! # Twisted conjugacy of norm-one points and of principal points -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Global Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

theorem transportUpperGramTwist {A B : Type} [Group A] [Group B] (f : A ≃* B)
    (t : A →* A) (u : B →* B) (hf : ∀ a, f (t a) = u (f a)) (x y : A) :
    IsTwistedConjugate ⊤ u (f x) (f y) ↔ IsTwistedConjugate ⊤ t x y := by
  constructor
  · rintro ⟨b, _, hb⟩
    obtain ⟨a, rfl⟩ := f.surjective b
    refine ⟨a, Subgroup.mem_top _, f.injective ?_⟩
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hf, hb]
  · rintro ⟨a, _, ha⟩
    refine ⟨f a, Subgroup.mem_top _, ?_⟩
    rw [← hf, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, ha]

variable {k : Type} [Field k] [NumberField k]

private theorem principalTwist (H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine H.X.left] (τ : Aut H) (x y : RationalGroupPoints k H) :
    IsTwistedConjugate ⊤ (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k k)) x y ↔
    IsTwistedConjugate (rationalNormOneSubgroup k H) (normOneAut k τ).toMonoidHom
      (rationalNormOne k H x) (rationalNormOne k H y) := by
  have he (z : RationalGroupPoints k H) :
      rationalNormOne k H (z⁻¹ * x * H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k k) z) =
        (rationalNormOne k H z)⁻¹ * rationalNormOne k H x *
          (normOneAut k τ).toMonoidHom (rationalNormOne k H z) := by
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, ← mapNormOne_rationalNormOne]
    rfl
  constructor
  · rintro ⟨z, _, hz⟩
    exact ⟨_, ⟨z, rfl⟩, (he z).symm.trans (congrArg _ hz)⟩
  · rintro ⟨_, ⟨z, rfl⟩, hz⟩
    exact ⟨z, Subgroup.mem_top _, rationalNormOne_injective k H ((he z).trans hz)⟩

variable {M L B : Type} [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "i" => restrictedScalarTorus D.basis s L
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "τ" => unitGaloisAut k L G D.generator
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "Y" => normOneSubgroup k H
local notation "E[" R "]" => upperGramPoints D.basis s L R
local notation "act[" R "]" => (show ((s).baseChange (L ⊗[k] R)).similitudes →*
    ((s).baseChange (L ⊗[k] R)).similitudes from
    (s).pointsMap (coefficientConjugate k L R D.generator))

/-- The positive scalar factor of an adelic twisted conjugator cancels. -/
theorem twistedConjugate_normOne_iff (x y : Y) :
    IsTwistedConjugate ⊤ ((H).affinePointsTarget (τ).asIso.hom (CommAlgCat.of k (Adeles k)))
      x.val y.val ↔ IsTwistedConjugate ⊤ θ x y := by
  constructor
  · rintro ⟨z, _, hz⟩
    have d := similitudeRestrictedTraceNormalization D
    let := d.finiteIndex
    let e := normOneDecompositionMulEquiv k H T i d.injective PUnit (splitTorus.gmIso _) d.central
    obtain ⟨⟨a, w⟩, rfl⟩ := e.surjective z
    let p := positivePointMap k H T i a
    have hp : adelicAut k τ p = p :=
      adelicAut_unitGaloisAut_positivePointMap k L G D.generator T (scalarTorus D.basis s) a
    change (p * w.val)⁻¹ * x.val * adelicAut k τ (p * w.val) = y.val at hz
    have hc : Commute p x.val := positivePointMap_commute k H T i d.central a _
    rw [_root_.map_mul, hp, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc x.val,
      ← hc.eq, mul_assoc p, ← mul_assoc p⁻¹, inv_mul_cancel, one_mul,
      ← mul_assoc] at hz
    exact ⟨w, Subgroup.mem_top _, Subtype.ext hz⟩
  · rintro ⟨z, _, hz⟩
    exact ⟨z.val, Subgroup.mem_top _, congrArg Subtype.val hz⟩

theorem upperGramPoints_adelicTwist_iff (x y : Y) :
    IsTwistedConjugate ⊤ act[Adeles k] (E[Adeles k] x.val) (E[Adeles k] y.val) ↔
      IsTwistedConjugate ⊤ θ x y := by
  refine Iff.trans ?_ (twistedConjugate_normOne_iff D x y)
  exact transportUpperGramTwist (E[Adeles k]) _ _ (upperGramPoints_twist D.basis s L D.generator) _ _

theorem upperGramPoints_rationalTwist_iff (x y : RationalGroupPoints k H) :
    IsTwistedConjugate ⊤ act[k] (E[k] x) (E[k] y) ↔
      IsTwistedConjugate (rationalNormOneSubgroup k H) θ
        (rationalNormOne k H x) (rationalNormOne k H y) := by
  refine Iff.trans ?_ (principalTwist H τ x y)
  exact transportUpperGramTwist (E[k]) _ _ (upperGramPoints_twist D.basis s L D.generator) _ _

end Langlands.BaseChange.Unitary
