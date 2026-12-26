import Langlands.Stabilization.Geometric.UnipotentRadicalCoordinates
import Langlands.Stabilization.Geometric.UnipotentHeckeEvaluation
import Langlands.Stabilization.Geometric.UnipotentMeasuredLevels
import Langlands.Stabilization.Geometric.UnipotentOutsideProof

/-! # Original-place series from normalized parabolic constant terms -/

noncomputable section
open Langlands.Global Langlands.HaarModulus MeasureTheory
open scoped NNReal Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 950000

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent GeometricTests
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {B : Type u}
    {A : CoefficientCase.{u,v,w,r} F}

/-- On a rational unipotent lift the powers fall into finitely many classes.
A positive character therefore takes the value one on this lift. -/
theorem UnipotentSeries.character_eq_one (Q : UnipotentSeries D B) [Fintype B] (y : B)
    (χ : Z.domain S (G.indices S (Q.P.rep y).i) →* ℝ≥0ˣ) :
    χ (Q.P.rep y).heightPoint = 1 := by
  let a := Q.P.rep y
  have hu : (G.component a.i).Unipotent a.x := by
    have h := (a.normalize_outside (Q.good _) (Q.P.unip y)).1
    rw [show a.s = 1 from Q.identity y, inv_one, one_mul] at h
    exact h
  let f (n : ℕ) : ↥(UnipotentIndices G S a.i) :=
    ⟨ConjClasses.mk (G.rationalAt S a.i (a.x ^ n)), a.x ^ n, hu.pow n, rfl⟩
  let := Q.componentFinite a.i
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hcon : IsConj (G.rationalAt S a.i (a.x ^ m)) (G.rationalAt S a.i (a.x ^ n)) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he)
  rw [map_pow, map_pow] at hcon
  obtain ⟨g,hg⟩ := isConj_iff.mp hcon
  obtain ⟨k,hk⟩ := (Z.heightCorrection T.arch).conjugator _ _ _
    (fun v => isConj_iff.mpr ⟨g v,congrFun hg v⟩)
  have hpow : k * a.heightPoint ^ m * k⁻¹ = a.heightPoint ^ n := Subtype.ext hk
  have he' : χ a.heightPoint ^ m = χ a.heightPoint ^ n := by
    have h := congrArg χ hpow
    rw [map_mul, map_mul, map_inv, map_pow, map_pow, mul_comm (χ k), mul_inv_cancel_right] at h
    exact h
  let z : ℝ≥0 := χ a.heightPoint
  have hz : z ^ m = z ^ n := by simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val he'
  have hpos : 0 < z := pos_of_ne_zero (χ a.heightPoint).ne_zero
  apply Units.ext
  rcases lt_trichotomy z 1 with h | h | h
  · exact (hmn ((pow_right_strictAnti₀ hpos h).injective hz)).elim
  · exact h
  · exact (hmn ((pow_right_strictMono₀ h).injective hz)).elim

namespace LeviInduction.Parabolic

variable {I : LeviInduction A} {Q : UnipotentSeries I.M.D B} {y : B} (C : I.Parabolic Q y)

/-- The Haar modulus of the action on the chosen radical, restricted to
the source height group. -/
def modulus : I.Source Q y →* ℝ≥0ˣ :=
  letI := C.D.compactU
  (restrictCharacter C.D.U C.D.M C.D.decomp.levi_le_normalizer).comp C.e

/-- The normalized constant term on the entire source component, with
probability measure on the compact group and the positive half modulus. -/
def IntegralFormula : Prop :=
  C.D.dk Set.univ = 1 ∧
  ∀ f : A.T.space, ∃ g : I.M.T.space, I.constantTerm f g ∧ ∀ a : I.Source Q y,
    g.val ⟨I.sourceIndex Q y,a⟩ = ((NNReal.sqrt (C.modulus a : ℝ≥0) : ℝ) : ℂ) *
      ∫ u : C.D.U, ∫ k : C.D.K, f.val ⟨A.G.indices A.V (I.targetIndex Q.P y),
        k.val⁻¹ * ((C.e a).val * u.val) * k.val⟩ ∂C.D.dk ∂C.D.du

variable {C}

theorem IntegralFormula.normalized [Fintype B] (h : C.IntegralFormula) : C.Normalized := by
  intro f
  obtain ⟨g,hg,he⟩ := h.2 f
  refine ⟨g,hg,fun t => ?_⟩
  dsimp only
  rw [he]
  have hm : C.modulus (t⁻¹ * (Q.P.rep y).heightPoint * t) = 1 := by
    rw [map_mul, map_mul, map_inv, Q.character_eq_one y, mul_one, inv_mul_cancel]
  rw [hm]
  simp

end LeviInduction.Parabolic

namespace CoefficientSystem.Resolved

variable [DecidableEq (Place F)] {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

theorem HeckeRealization.smooth_support (M : X.HeckeRealization) (ha : A ∈ X.cases) :
    ∀ f : A.T.space, SmoothOnDomain A.Z A.V f.val ∧ CompactSupportMod A.Z A.V f.val := by
  have h : ∀ f : (M.H ha).toCase.T.space,
      SmoothOnDomain (M.H ha).toCase.Z (M.H ha).toCase.V f.val ∧
      CompactSupportMod (M.H ha).toCase.Z (M.H ha).toCase.V f.val :=
    fun f => ⟨f.property.2.1,f.property.2.2.1⟩
  rw [M.eq ha] at h
  exact h

namespace RawFamilies

variable (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})

/-- Rational parabolics and the normalized integral on their source components
at the original set of places. The source labels use the fixed raw family. -/
structure Parabolics (A : CoefficientCase.{u,v,w,r} F) where
  L : X.LeviData A
  [order : PartialOrder L.L.Index]
  representatives : A.G.UnipotentRepresentatives A.V
  factors : ∀ i b, (L.L.levi i).Parabolic (H.series hl (L.member i)) b
  algebraic : ∀ i b, (factors i b).RadicalModel
  normalized : ∀ i b, (factors i b).IntegralFormula

/-- Build every measure in the original level using the same labels,
quotient measures and tests as the raw invariant series. -/
def original (M : X.HeckeRealization) (ha : A ∈ X.cases) (P : H.Parabolics hl A)
    (hd : ∀ i, (P.L.L.levi i).M.T.ApproximatesSmooth)
    (hs : UnipotentRadicalSupportStatement.{u,v,w,r,u}) (hc : ConjugacyMeasureStatement.{u})
    (ho : OrbitalMeasureExpansionStatement.{u,u,u}) (hp : ParabolicConjugacyMeasureStatement.{u})
    (hr : UnipotentRadicalCellsStatement.{u}) : H.Original hl A where
  L := P.L
  order := P.order
  radical i b := by
    let := (A.G.finite_rationalUnipotentLabels (S := A.V) (fun v _ => H.finite ha v)).fintype
    let I := P.L.L.levi i
    let := (I.M.G.finite_rationalUnipotentLabels (S := I.M.V)
      (fun v _ => H.finite (P.L.member i) v)).fintype
    let Q := H.series hl (P.L.member i)
    exact (P.factors i b).radicalMeasure (H.series hl ha) unipotentBounded hs hc ho hp
      (Q.exists_nonzero unipotentBounded (hd i) (M.smooth_support (P.L.member i)) (Q.P.rep b).i)
      ((P.algebraic i b).ae_cells hr P.representatives) (P.normalized i b).normalized

end RawFamilies
end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
