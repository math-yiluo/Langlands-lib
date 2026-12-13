import Langlands.BaseChange.Unitary.SimilitudeTwistedNormOne
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramRealization

/-! # The norm-one condition under translation of Gram coordinates -/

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

open scoped NNReal

variable {k : Type} [Field k] [NumberField k]

theorem IsSimilitudeAdelicNormClass.of_orderedNorm_eq
    {G H : GroupScheme (Spec (CommRingCat.of k))} {j : G ⟶ H} {τ : Aut H} {l : ℕ}
    {g : RationalGroupPoints k G} {y z : AdelicGroupPoints k H}
    (hy : IsSimilitudeAdelicNormClass j τ l g y)
    (he : similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k))) l y =
      similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k))) l z) :
    IsSimilitudeAdelicNormClass j τ l g z := by
  have hn (v : Place k) (x : AdelicGroupPoints k H) := similitudeOrderedNorm_map (atPlace k H v)
    (T := H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k)))
    (S := H.affinePointsTarget τ.asIso.hom (placeCompletion k v)) (atPlace_map k H τ.asIso.hom v) l x
  have ht (v : Place k) := ((hn v y).symm.trans (congrArg (atPlace k H v) he)).trans (hn v z)
  constructor
  · intro v
    exact (congrArg (fun u => SimilitudeStablyConjugate (G := H) (F := v.Completion) u
      (G.affinePointsTarget j _ (atPlace k G (.inl v) (rational k G g)))) (ht (.inl v))).mp (hy.1 v)
  · intro v
    exact (congrArg (fun u => SimilitudeStablyConjugate (G := H) (F := FiniteCompletion k v) u
      (G.affinePointsTarget j _ (atPlace k G (.inr v) (rational k G g)))) (ht (.inr v))).mp (hy.2 v)

private theorem orderedNorm_id {X : Type} [Group X] (m : ℕ) (x : X) :
    similitudeOrderedNorm (MonoidHom.id X) m x = x ^ m := by
  induction m with
  | zero => simp [similitudeOrderedNorm]
  | succ m ih => simp [similitudeOrderedNorm_succ, ih, pow_succ]

variable {M L B : Type} [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "i" => restrictedScalarTorus D.basis s L
local notation "Tm" => Gm (Spec (CommRingCat.of k))
local notation "τ" => unitGaloisAut k L G D.generator
local notation "Y" => normOneSubgroup k H
local notation "E[" R "]" => upperGramPoints D.basis s L R
local notation "act[" R "]" => (show ((s).baseChange (L ⊗[k] R)).similitudes →*
    ((s).baseChange (L ⊗[k] R)).similitudes from
    (s).pointsMap (coefficientConjugate k L R D.generator))
local notation "θ" => (H).affinePointsTarget (τ).asIso.hom (CommAlgCat.of k (Adeles k))

/-- Each character norm is invariant under the cyclic action on the restriction of scalars. -/
theorem characterNorm_unitGaloisAut (χ : AlgebraicCharacter k H) (x : AdelicGroupPoints k H) :
    characterNorm k H χ (θ x) = characterNorm k H χ x := by
  have d := similitudeRestrictedTraceNormalization D
  let := d.finiteIndex
  let e := normOneDecompositionMulEquiv k H Tm i d.injective PUnit (splitTorus.gmIso _) d.central
  obtain ⟨⟨a, w⟩, rfl⟩ := e.surjective x
  let p := positivePointMap k H Tm i a
  have hp : adelicAut k τ p = p :=
    adelicAut_unitGaloisAut_positivePointMap k L G D.generator Tm (scalarTorus D.basis s) a
  have hw : characterNorm k H χ (adelicAut k τ w.val) = 1 :=
    (mem_normOneSubgroup k H _).mp ((normOneAut k τ) w).property χ
  change characterNorm k H χ (adelicAut k τ (p * w.val)) = characterNorm k H χ (p * w.val)
  rw [_root_.map_mul, hp, _root_.map_mul, _root_.map_mul, hw, (mem_normOneSubgroup k H _).mp w.property χ]

/-- The ordered norm detects membership in the adelic norm-one subgroup. -/
theorem mem_normOne_of_orderedNorm_eq {y : Y} {z : AdelicGroupPoints k H}
    (he : similitudeOrderedNorm θ l y.val = similitudeOrderedNorm θ l z) : z ∈ Y := by
  rw [mem_normOneSubgroup]
  intro χ
  have hn (x : AdelicGroupPoints k H) : characterNorm k H χ (similitudeOrderedNorm θ l x) =
      characterNorm k H χ x ^ l :=
    (similitudeOrderedNorm_map (characterNorm k H χ).toMonoidHom (T := θ)
      (S := MonoidHom.id _) (characterNorm_unitGaloisAut D χ) l x).trans (orderedNorm_id l _)
  have h := congrArg (characterNorm k H χ) he.symm
  rw [hn, hn, (mem_normOneSubgroup k H _).mp y.property χ, one_pow] at h
  apply Units.ext
  have h' := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h'
  exact (pow_eq_one_iff_of_nonneg zero_le D.cyclic.pos.ne').mp h'

theorem orderedNorm_eq_of_upperGramPoints {y z : AdelicGroupPoints k H}
    (he : similitudeOrderedNorm act[Adeles k] l (E[Adeles k] y) =
      similitudeOrderedNorm act[Adeles k] l (E[Adeles k] z)) :
    similitudeOrderedNorm θ l y = similitudeOrderedNorm θ l z := by
  have hn := similitudeOrderedNorm_map (E[Adeles k]).toMonoidHom (T := θ)
    (S := act[Adeles k]) (fun x => upperGramPoints_twist D.basis s L D.generator x) l
  exact (E[Adeles k]).injective ((hn y).trans (he.trans (hn z).symm))

end Langlands.BaseChange.Unitary
