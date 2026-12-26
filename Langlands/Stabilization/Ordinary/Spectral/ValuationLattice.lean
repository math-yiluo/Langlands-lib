import Langlands.Stabilization.Ordinary.Spectral.CentralPowers
import Langlands.Stabilization.Local.Weighted.SourceExtension
import Langlands.Representation.Plancherel.RationalUnramifiedCharacterCoordinates
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # Lattice coordinates on the ordinary source of local transfer -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : GroupScheme (Spec (CommRingCat.of F)))

/-- Standard lattice of rank the rank of the actual rational valuation image. -/
abbrev valuationLattice : AddSubgroup (Fin (rationalImageRank M) → ℝ) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin (rationalImageRank M))))).toAddSubgroup

theorem valuationLattice_full : Local.Spectral.FullLattice (valuationLattice M) :=
  ⟨_, Pi.basisFun ℝ (Fin (rationalImageRank M)), rfl⟩

/-- Give the chosen basis of the valuation image unit coordinates. -/
def valuationCoordinates (hM : IsConnectedReductive M) :
    Additive (rationalDiscreteValuationImage M) ≃+ valuationLattice M :=
  ((rationalReductiveValuationBasis M hM).equiv
    ((Pi.basisFun ℝ (Fin (rationalImageRank M))).restrictScalars ℤ) (Equiv.refl _)).toAddEquiv

variable {M} {θ : M ≅ M}

theorem ordinary_log_ker (hθ : θ = Iso.refl M) :
    (twistedLog θ).ker = (rationalValuationImageProjection M).toAdditive.ker := by
  subst θ
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hc := neg_ne_zero.mpr (Real.log_pos hq).ne'
  ext g
  change twistedLog (Iso.refl M) g = 0 ↔ rationalValuationImageProjection M g.toMul = 1
  rw [← MonoidHom.mem_ker, rationalValuationImageProjection_ker,
    ← rationalNormLogarithm_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    apply Multiplicative.toAdd.injective
    ext χ
    let χ' : FixedCharacter (Iso.refl M) := ⟨χ, by change characterRestrict (𝟙 M) χ = χ; rfl⟩
    have hz := congrFun h χ'
    change -Real.log (LocalField.residueCardinality F : ℝ) *
      (rationalNormLogarithm M g.toMul).toAdd χ = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_left hc
  · intro h
    funext χ
    change -Real.log (LocalField.residueCardinality F : ℝ) *
      (rationalNormLogarithm M g.toMul).toAdd χ.val = 0
    simp [h]

/-- Identify logarithmic heights with valuation coordinates via the common kernel. -/
def ordinaryLogEquiv (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M) :
    HeightImage θ ≃+ valuationLattice M :=
  (QuotientAddGroup.quotientKerEquivRange (twistedLog θ)).symm.trans
    ((QuotientAddGroup.liftEquiv (twistedLog θ).ker
      (show Function.Surjective (rationalValuationImageProjection M).toAdditive from
        fun x => by
          obtain ⟨g, hg⟩ := rationalValuationImageProjection_surjective M x.toMul
          exact ⟨Additive.ofMul g, congrArg Additive.ofMul hg⟩) (ordinary_log_ker hθ)).trans
      (valuationCoordinates M hM))

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

/-- The lattice-valued chart of the ordinary group, with origin zero. -/
abbrev ordinaryChart (hM : IsConnectedReductive M) :=
  valuationChart M (valuationCoordinates M hM).toAddMonoidHom 0

theorem ordinaryLogEquiv_height (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M)
    (g : rationalPoints M) :
    ordinaryLogEquiv hM hθ ((twistedHeight θ).height g) = (ordinaryChart hM).height g := by
  change ordinaryLogEquiv hM hθ (0 + (twistedLog θ).rangeRestrict (Additive.ofMul g)) =
    0 + valuationCoordinates M hM (Additive.ofMul (rationalValuationImageProjection M g))
  rw [zero_add, zero_add]
  let q := QuotientAddGroup.quotientKerEquivRange (twistedLog θ)
  have he : q (QuotientAddGroup.mk (Additive.ofMul g)) =
      (twistedLog θ).rangeRestrict (Additive.ofMul g) := rfl
  rw [← he]
  simp only [ordinaryLogEquiv, AddEquiv.trans_apply, q, AddEquiv.symm_apply_apply]
  rfl

theorem ordinaryChart_cut (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M)
    (x : HeightImage θ) :
    (ordinaryChart hM).cut (HeightChart.point (ordinaryLogEquiv hM hθ x)) =
      (twistedHeight θ).cut (HeightChart.point x) := by
  ext f g
  change HeightChart.point (ordinaryLogEquiv hM hθ x) ((ordinaryChart hM).height g) * f g =
    HeightChart.point x ((twistedHeight θ).height g) * f g
  rw [← ordinaryLogEquiv_height hM hθ]
  unfold HeightChart.point
  by_cases h : (twistedHeight θ).height g = x
  · rw [ite_eq_left h, ite_eq_left (congrArg (ordinaryLogEquiv hM hθ) h)]
  · rw [ite_eq_right h, ite_eq_right ((ordinaryLogEquiv hM hθ).injective.ne h)]

theorem ordinaryChart_ac (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M) :
    (twistedHeight θ).ac = (ordinaryChart hM).ac := by
  apply Submodule.ext
  intro f
  constructor
  · rintro ⟨h, hf⟩
    refine ⟨h, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (ordinaryLogEquiv hM hθ).surjective y
    rw [ordinaryChart_cut]
    exact hf x
  · rintro ⟨h, hf⟩
    refine ⟨h, fun x => ?_⟩
    rw [← ordinaryChart_cut hM hθ]
    exact hf _

/-- The identity on functions reinterpreted in valuation coordinates. -/
def ordinaryTestEquiv (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M) :
    (twistedHeight θ).ac ≃ₗ[ℂ] (ordinaryChart hM).ac :=
  LinearEquiv.ofEq _ _ (ordinaryChart_ac hM hθ)

theorem ordinaryChart_slice (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M)
    (x : HeightImage θ) (φ : (twistedHeight θ).ac) :
    (ordinaryChart hM).slice (ordinaryLogEquiv hM hθ x) (ordinaryTestEquiv hM hθ φ) =
      (twistedHeight θ).slice x φ := by
  apply Subtype.ext
  exact DFunLike.congr_fun (ordinaryChart_cut hM hθ x) φ.val

variable (A : SourceSpace F) (hα : A.α = Iso.refl A.G)

/-- Retain the normalized orbital integrals of the source and index their
height slices by the valuation lattice. -/
def ordinarySourceChart (hα : A.α = Iso.refl A.G) :
    OrbitalChart (ordinaryChart A.D.reductive) (Regular A.α) where
  haar := A.tests.haar
  ht p := (ordinaryChart A.D.reductive).height p.val
  value := A.D.normalized A.d
  atHeight p b f := by
    let e := ordinaryLogEquiv A.D.reductive hα
    have he (g : rationalPoints A.G) : e ((twistedHeight A.α).height g) =
        (ordinaryChart A.D.reductive).height g := ordinaryLogEquiv_height _ _ g
    have hc : (ordinaryChart A.D.reductive).compactCut b f =
        (twistedHeight A.α).compactCut (b ∘ e) f := by
      apply Subtype.ext
      funext g
      change b ((ordinaryChart A.D.reductive).height g) * f g =
        b (e ((twistedHeight A.α).height g)) * f g
      rw [he]
    rw [hc, ← he]
    exact (sourceChart A).atHeight p (b ∘ e) f

theorem ordinarySourceChart_compact : (ordinarySourceChart A hα).compact = A.tests := rfl

theorem ordinarySourceChart_orbital (p : Regular A.α) (φ : (twistedHeight A.α).ac) :
    (ordinarySourceChart A hα).almost.orbital p (ordinaryTestEquiv A.D.reductive hα φ) =
      (sourceChart A).almost.orbital p φ := by
  change A.D.normalized A.d p ((ordinaryChart A.D.reductive).slice
    ((ordinaryChart A.D.reductive).height p.val) _) = _
  rw [← ordinaryLogEquiv_height A.D.reductive hα, ordinaryChart_slice]
  rfl

end Langlands.Stabilization.Ordinary.Spectral
