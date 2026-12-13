import Langlands.BaseChange.Unitary.SimilitudeTwistedStableConjugator
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryAdelicConjugator
import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

/-! # Gram witnesses of adelic norm classes -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Shimura
open Langlands.GroupScheme Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k : Type} [Field k] [NumberField k]

private theorem stableClass_orderedNorm {G H : GroupScheme (Spec (CommRingCat.of k))}
    (j : G ⟶ H) (τ : Aut H) (l : ℕ) {g : RationalGroupPoints k G} {y : AdelicGroupPoints k H}
    (hy : IsSimilitudeAdelicNormClass j τ l g y) :
    IsSimilitudeAdelicStableClass (G.affinePointsTarget j _ g)
      (similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k))) l y) := by
  have hr : rational k H (G.affinePointsTarget j _ g) = map k G H j (rational k G g) :=
    DFunLike.congr_fun (rational_naturality k G j) g
  have hn (v : Place k) : atPlace k H v (similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k))) l y) =
      similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (placeCompletion k v)) l
        (atPlace k H v y) := similitudeOrderedNorm_map (atPlace k H v)
    (T := H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k))) (S := H.affinePointsTarget τ.asIso.hom (placeCompletion k v))
    (atPlace_map k H τ.asIso.hom v) l y
  constructor
  · intro v
    rw [hr, atPlace_map, hn]
    exact IsTwistedConjugate.symm (hy.1 v)
  · intro v
    rw [hr, atPlace_map, hn]
    exact IsTwistedConjugate.symm (hy.2 v)

private theorem upperGramPoints_orderedNorm {A R L : Type} [Ring A] [Algebra k A]
    [CommRing R] [Algebra k R] [Field L] [Algebra k L] [FiniteDimensional k L]
    {d : ℕ} (b : Module.Basis (Fin d) k A) (s : AlgebraInvolution k A) (σ : L ≃ₐ[k] L) (l : ℕ)
    (y : (AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L (globalSimilitudeGroup b s))).affinePoints (CommAlgCat.of k R)) :
    upperGramPoints b s L R (similitudeOrderedNorm
      ((AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L (globalSimilitudeGroup b s))).affinePointsTarget
        (AffineWeil.unitGaloisAction k L (globalSimilitudeGroup b s) σ) (CommAlgCat.of k R)) l y) =
      similitudeOrderedNorm (show (s.baseChange (L ⊗[k] R)).similitudes →*
        (s.baseChange (L ⊗[k] R)).similitudes from s.pointsMap (coefficientConjugate k L R σ)) l
        (upperGramPoints b s L R y) := by
  apply similitudeOrderedNorm_map (upperGramPoints b s L R).toMonoidHom
  intro z
  exact upperGramPoints_twist b s L σ z

private theorem stablePrincipal_orderedNorm {G H : GroupScheme (Spec (CommRingCat.of k))}
    (j : G ⟶ H) (τ : Aut H) (l : ℕ) {g : RationalGroupPoints k G} {y : RationalGroupPoints k H}
    (hy : IsSimilitudeAdelicNormClass j τ l g (rational k H y)) :
    IsSimilitudeAdelicStableClass (G.affinePointsTarget j _ g)
      (rational k H (similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k k)) l y)) := by
  have hr : ∀ z, rational k H (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k k) z) =
      H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k)) (rational k H z) :=
    DFunLike.congr_fun (rational_naturality k H τ.asIso.hom)
  have hn := similitudeOrderedNorm_map (rational k H)
    (T := H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k k))
    (S := H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k (Adeles k))) hr l y
  exact hn.symm ▸ stableClass_orderedNorm j τ l hy

variable {M L B K P : Type}
  [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [Field P] [Algebra k K] [Algebra k P] [Algebra K P] [Algebra M P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "E[" R "]" => upperGramPoints D.basis s L R
local notation "V" => L ⊗[k] Adeles k
local notation "t" => (s).baseChange (V)
local notation "g₀[" g "]" =>
  (s).basePointsEquiv.symm (affinePointsEquiv D.basis s (CommAlgCat.of k k) g)
local notation "act" => (show (t).similitudes →* (t).similitudes from
  (s).pointsMap (coefficientConjugate k L (Adeles k) D.generator))

private theorem upperGramPoints_principal_unit (g : RationalGroupPoints k G) :
    E[Adeles k] (rational k H ((G).affinePointsTarget j _ g)) = (s).diagonalPoints (V) g₀[g] := by
  have hr : rational k H ((G).affinePointsTarget j _ g) = map k G H j (rational k G g) :=
    DFunLike.congr_fun (rational_naturality k G j) g
  rw [hr]
  refine (upperGramPoints_unit D.basis s L (R := Adeles k) (rational k G g)).trans ?_
  rw [affinePointsEquiv_principal D g]
  exact (s).pointsMap_diagonalPoints _ _

omit [IsScalarTower k M P] in
/-- The ordered norm in the upper algebra has an adelic Gram witness. -/
theorem exists_adelicTwistedGram [CharZero K] {g : RationalGroupPoints k G}
    (C : SimilitudeRegularCentralizerFields D K P g) {y : AdelicGroupPoints k H}
    (hy : IsSimilitudeAdelicNormClass j τ l g y) :
    Nonempty (TwistedGramWitness (R := Adeles k) (K := K) C.centralizer D.generator l
      (E[Adeles k] y)) := by
  have h := stableClass_orderedNorm j τ l hy
  have he := upperGramPoints_of_adelicStableClass D.basis s L h
  have hn := upperGramPoints_orderedNorm (R := Adeles k) D.basis s D.generator l y
  dsimp only at he
  rw [upperGramPoints_principal_unit D g] at he
  rw [unitGaloisAut_hom] at he
  simp only [hn] at he
  let : FiniteDimensional k B := Module.Finite.of_basis D.basis
  let : IsSimpleRing B := D.simple
  have hc := isConj_extended_of_local C.centralizer D.divisionAfterExtension
    ((t).underlyingUnit (similitudeOrderedNorm act l (E[Adeles k] y))) he.2
  obtain ⟨w, hw⟩ := isConj_iff.mp hc
  exact exists_twistedGramWitness (R := Adeles k) (K := K) (y := E[Adeles k] y) C.centralizer
    C.involutionNorm D.cyclic w⁻¹
    (by rw [inv_inv]; exact hw) he.1.symm

private theorem upperGramPoints_rational_unit (g : RationalGroupPoints k G) :
    E[k] ((G).affinePointsTarget j _ g) = (s).diagonalPoints (L ⊗[k] k) g₀[g] := by
  refine (upperGramPoints_unit D.basis s L (R := k) g).trans ?_
  have hg := (s).basePointsEquiv.apply_symm_apply (affinePointsEquiv D.basis s (CommAlgCat.of k k) g)
  exact (congrArg ((s).pointsMap (cyclicInclusion k L k)) hg.symm).trans
    ((s).pointsMap_diagonalPoints _ g₀[g])

omit [IsScalarTower k M P] in
/-- Principal norm classes admit witnesses already over the ground field. -/
theorem exists_rationalTwistedGram [CharZero K] {g : RationalGroupPoints k G}
    (C : SimilitudeRegularCentralizerFields D K P g) {y : RationalGroupPoints k H}
    (hy : IsSimilitudeAdelicNormClass j τ l g (rational k H y)) :
    Nonempty (TwistedGramWitness (R := k) (K := K) C.centralizer D.generator l
      (E[k] y)) := by
  have h := stablePrincipal_orderedNorm j τ l hy
  have he := upperGramPoints_of_stablePrincipal D.basis s L D.v₁ (h.2 D.v₁)
  have hn := upperGramPoints_orderedNorm (R := k) D.basis s D.generator l y
  rw [upperGramPoints_rational_unit D g] at he
  rw [unitGaloisAut_hom] at he
  simp only [hn] at he
  obtain ⟨w, hw⟩ := isConj_iff.mp he.2
  exact exists_twistedGramWitness (R := k) (K := K) (y := E[k] y) C.centralizer
    C.involutionNorm D.cyclic w⁻¹
    (by rw [inv_inv]; exact hw) he.1.symm

end Langlands.BaseChange.Unitary
