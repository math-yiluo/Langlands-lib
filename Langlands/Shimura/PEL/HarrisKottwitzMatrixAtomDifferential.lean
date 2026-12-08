import Langlands.Shimura.PEL.HarrisKottwitzMatrixAtomMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzMatrixComplementLieGroup
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductIntertwiner
import Langlands.Representation.Archimedean.IsotypicHilbertEvaluation

/-! # The matrix differential of a compact-complement atom -/

noncomputable section

open Langlands.Archimedean Langlands.FiniteVectors
open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "J" => harrisMatrixCompactComplement n d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "Lc" => ({i : I // i ≠ d} → Matrix (Fin n) (Fin n) ℂ)
local notation "revM" => Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))
local notation "Pc" => harrisMatrixComplementLieProjection n d
local notation "incL" => harrisMatrixComplementLieInclusion n d
local notation "eU" => harrisMatrixUnitaryProductEquiv n d

/-- Restrict to the complement places and reverse each matrix index. -/
def harrisMatrixComplementLieRestriction : L →ₗ⁅ℂ⁆ Lc where
  toFun Y i := revM (Y.matrices i.val)
  map_add' Y Z := funext fun i => (revM).map_add (Y.matrices i.val) (Z.matrices i.val)
  map_smul' z Y := funext fun i =>
    (revM).toLinearMap.map_smul z (Y.matrices i.val)
  map_lie' {Y Z} := funext fun i =>
    (revM).toLieEquiv.map_lie (Y.matrices i.val) (Z.matrices i.val)

local notation "resL" => harrisMatrixComplementLieRestriction n d

omit [DecidableEq I] in
theorem harrisMatrixComplementLieRestriction_apply (Y : L) (i : {i : I // i ≠ d}) :
    resL Y i = revM (Y.matrices i.val) :=
  rfl

theorem harrisMatrixComplementLieInclusion_restriction (Y : L) :
    incL (resL Y) = Pc Y := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  change (if hi : i = d then 0 else revM (revM (Y.matrices i))) = _
  rw [harrisMatrixComplementLieProjection_matrices]
  by_cases hi : i = d
  · simp [hi]
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    ext p q
    change Y.matrices i (Fin.rev (Fin.rev p)) (Fin.rev (Fin.rev q)) = Y.matrices i p q
    rw [Fin.rev_rev, Fin.rev_rev]

private theorem complement_exp (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) (t : ℝ) :
    (((eU).symm (harrisUnitaryExpCurve Y hY t)).2 : U) =
      harrisUnitaryExpCurve (Pc Y) (harrisMatrixComplementLieProjection_realForm n d hY) t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  rw [harrisMatrixUnitaryProductEquiv_symm_snd_coord]
  change (if i = d then 1 else NormedSpace.exp (t • Y.matrices i)) =
    NormedSpace.exp (t • (Pc Y).matrices i)
  rw [harrisMatrixComplementLieProjection_matrices]
  by_cases hi : i = d <;> simp [hi, NormedSpace.exp_zero]

variable [Finite I]
  (R : HarrisMatrixRealRepresentation.{u,h} n I d)
  (X : Subrepresentation (normCompactRepresentation (harrisMatrixCompactComplement n d) R.action))
  [FiniteDimensional ℂ X.toSubmodule]
  (hX : X.toSubmodule ≤
    (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule)

local notation "b" => stdOrthonormalBasis ℂ ↥X.toSubmodule
local notation "m" => Module.finrank ℂ ↥X.toSubmodule
local notation "ξX" => harrisMatrixComplementLieAction n d R X hX
local notation "τ" => harrisMatrixAtomType n d R X

/-- The complement Lie action on an atom, written in the same basis as its matrix type. -/
def harrisMatrixAtomDifferential : L →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ :=
  (LinearMap.toMatrixAlgEquiv (b).toBasis).toLieEquiv.toLieHom.comp ((ξX).comp resL)

local notation "dτ" => harrisMatrixAtomDifferential n d R X hX

theorem harrisMatrixAtomDifferential_apply (Y : L) (i j : Fin m) :
    dτ Y i j = (b).repr (ξX (resL Y) (b j)) i :=
  LinearMap.toMatrixAlgEquiv_apply (b).toBasis _ _ _

theorem harrisMatrixAtomType_hasDerivAt (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d)
    (i j : Fin m) :
    HasDerivAt (fun t => τ ((eU).symm (harrisUnitaryExpCurve Y hY t)).2 i j) (dτ Y i j) 0 := by
  have h := R.differentiates (Pc Y) (harrisMatrixComplementLieProjection_realForm n d hY)
    (Submodule.inclusion hX (b j))
  have h' := ((innerSL ℂ (b i : R.Space)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hderiv : dτ Y i j = ⟪(b i : R.Space), (R.lie (Pc Y) (Submodule.inclusion hX (b j)) :
      R.Space)⟫_ℂ := by
    rw [harrisMatrixAtomDifferential_apply, OrthonormalBasis.repr_apply_apply]
    change ⟪(b i : R.Space), (R.lie (incL (resL Y)) (Submodule.inclusion hX (b j)) :
      R.Space)⟫_ℂ = _
    rw [harrisMatrixComplementLieInclusion_restriction]
  rw [hderiv]
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change ⟪(b i : R.Space), R.action (((eU).symm (harrisUnitaryExpCurve Y hY t)).2 : U)
    (b j : R.Space)⟫_ℂ = _
  rw [complement_exp]
  rfl

local notation "Rfin" =>
  (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule

/-- Isotypic Hilbert evaluation gives product coordinates for the compact-finite Lie action. -/
theorem exists_harrisMatrixAtomFiniteIntertwiner (hA : IsAtom X)
    (hu : ∀ (g : U) (x y : R.Space), ⟪R.action g x, R.action g y⟫_ℂ = ⟪x, y⟫_ℂ) :
    let T := harrisMatrixAtomMultiplicity n d R X hA hu
    let Tfin := (FiniteVectors.subrepresentation (harrisMatrixCompactAction n Unit () T.action)).toSubmodule
    ∃ f : Rfin ≃ₗ[ℂ] (Fin m → Tfin), ∀ (Y : L) (x : Rfin) (i : Fin m),
      f (R.lie Y x) i = T.lie (harrisFactorLieProjection n d Y) (f x i) +
        ∑ j, dτ Y i j • f x j := by
  let T := harrisMatrixAtomMultiplicity n d R X hA hu
  let inc := harrisFactorInclusion n d
  have hgen (g : U) :
      ∃ (a : HarrisUnitaryGroup n Unit ()) (c : J), g = inc a * c.val :=
    ⟨((eU).symm g).1, ((eU).symm g).2, ((eU).apply_symm_apply g).symm⟩
  obtain ⟨E, hE⟩ := isotypicHilbertEvaluation R.action J τ inc
    (harrisMatrixCompactComplement_commute n d) (fun c => hu c.val)
    (harrisMatrixAtomType_unitary n d R X hu) (harrisMatrixAtomType_irreducible n d R X hA)
    R.irreducible hgen (harrisMatrixAtomType_nontrivial n d R X hA)
  let e := E.toContinuousLinearEquiv
  refine exists_harrisMatrixProductFiniteIntertwiner n d T τ dτ R
    (harrisMatrixAtomType_hasDerivAt n d R X hX) e fun g x => ?_
  let p := (eU).symm g
  have hgp : inc p.1 * (p.2 : U) = g := (eU).apply_symm_apply g
  change E (harrisMatrixProductAction n d T τ g x) = R.action g (E x)
  rw [← hgp, ← hE p.1 p.2 x]
  apply congrArg E
  ext i
  rw [harrisMatrixProductAction_apply]
  change ∑ j, τ ((eU).symm ((eU) p)).2 i j • T.action ((eU).symm ((eU) p)).1 (x j) =
    ∑ j, τ p.2 i j • T.action p.1 (x j)
  rw [ContinuousMulEquiv.symm_apply_apply]

end Langlands.Shimura.KottwitzReal
