import Langlands.Stabilization.Global.HeckeOrthogonalPower
import Langlands.Stabilization.Global.HeckeWeilPower
import Langlands.Stabilization.Global.HeckeTestChart
import Langlands.TraceFormula.AdelicAutFactors
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # The three twisted presentations and their adelic test spaces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Endoscopy.EvenOrthogonal Langlands.Endoscopy.Truncation
open MatrixModel
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Global.HeckeTwistChart

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Write an algebraic twist in one of the three standard sets of coordinates. -/
def Presented (a : G ≅ G) : Prop :=
  (∃ (n : ℕ) (_ : 0 < n) (e : G ≅ Pinned.group F n),
    a.hom ≫ e.hom = e.hom ≫ (pinnedIso (CommRingCat.of F) n).hom) ∨
  (∃ (m : ℕ) (d : Fˣ) (e : G ≅ scheme m d) (θ : scheme m d ≅ scheme m d)
      (r : full m d), HeckeOrthogonalPower.Represents m d θ r ∧
    a.hom ≫ e.hom = e.hom ≫ θ.hom) ∨
  (∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (n : ℕ) (_ : 0 < n) (e : G ≅ HeckeWeilPower.group F E n)
      (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ),
    a.hom ≫ e.hom = e.hom ≫ (HeckeWeilPower.twist F E n σ hσ).hom)

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

def Inverts (a : G ≅ G) : Prop :=
  ∀ z ∈ canonicalSubgroup F G, AdelicGroupPoints.map F G G a.hom z = z⁻¹

theorem pullback {a : G ≅ G} {θ : H ≅ H} (e : G ≅ H)
    (he : a.hom ≫ e.hom = e.hom ≫ θ.hom) (hi : Inverts θ) : Inverts a := by
  intro z hz
  have inj : Function.Injective (AdelicGroupPoints.map F G H e.hom) := by
    apply Function.LeftInverse.injective (g := AdelicGroupPoints.map F H G e.inv)
    intro x
    rw [map_comp_apply, e.hom_inv_id, map_id_apply]
  apply inj
  rw [map_comp_apply, he, ← map_comp_apply, map_inv]
  exact hi _ (map_mem_canonicalSubgroup e hz)

theorem Presented.inverts {a : G ≅ G} (p : Presented a) (hG : IsConnectedReductive G) :
    Inverts a := by
  rcases p with ⟨n, hn, e, he⟩ | ⟨m, d, e, θ, r, hr, he⟩ | ⟨E, _, _, _, n, hn, e, σ, hσ, he⟩
  · exact pullback (θ := pinnedIso (CommRingCat.of F) n) e he
      (Pinned.theta_centre F n hn)
  · have hH := IsConnectedReductive.of_iso e.symm hG
    let := hH.smooth
    exact pullback (θ := θ) e he (HeckeCentralPower.inversion θ hH
      (by decide : 0 < 2) (HeckeOrthogonalPower.killed m d θ r hr))
  · have hH := IsConnectedReductive.of_iso e.symm hG
    exact pullback (θ := HeckeWeilPower.twist F E n σ hσ) e he
      (HeckeCentralPower.inversion _ hH hn (HeckeWeilPower.killed F E n σ hσ))

theorem Inverts.fixed {a : G ≅ G} (hi : Inverts a) (hG : IsConnectedReductive G)
    (z : AdelicGroupPoints F G) (hz : z ∈ canonicalSubgroup F G)
    (hf : AdelicGroupPoints.map F G G a.hom z = z) : z = 1 := by
  have h : z = z⁻¹ := hf.symm.trans (hi z hz)
  let b : canonicalSubgroup F G := ⟨z, hz⟩
  suffices b = 1 from congrArg Subtype.val this
  have hb : b = b⁻¹ := Subtype.ext h
  let L := positiveCentreLogEquiv F G hG
  have hc : (L b).toAdd = -(L b).toAdd := by
    exact congrArg Multiplicative.toAdd ((congrArg L hb).trans (map_inv L b))
  apply L.injective
  rw [map_one]
  exact Multiplicative.toAdd.injective (by
    change (L b).toAdd = 0
    have h2 : (2 : ℝ) • (L b).toAdd = 0 := by
      rw [two_smul, ← eq_neg_iff_add_eq_zero]
      exact hc
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num))

omit [LocallyOfFiniteType G.X.hom] in
theorem finite_action (a : Aut G) :
    ∃ φ : FiniteAdelicGroupPoints F G →ₜ* FiniteAdelicGroupPoints F G,
      ∀ x, adelicAut F a (ofFinite F G x) = ofFinite F G (φ x) := by
  let φ := (finite F G).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom (adelicAut F a)).comp (ofFinite F G))
  refine ⟨φ, fun x => ?_⟩
  apply (split F G).injective
  rw [split_apply, split_apply, (adelicAutFactors F a).2.2.1,
    infinite_ofFinite, map_one, infinite_ofFinite, finite_ofFinite]
  rfl

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}

/-- Choices of central subgroup, origin, compact subgroup and levels. -/
structure Choices (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (T : AdelicTwist F X.G) (K : AdelicLevels F X.G) : Prop where
  positive : X.D.X ≤ canonicalSubgroup F X.G
  theta : ∀ x, X.D.θ x = adelicAut F T.theta x
  compact : T.K = X.D.K
  invariant : ∀ k, infiniteAut F T.theta k ∈ T.K ↔ k ∈ T.K
  level : K.L = X.U.K

theorem Choices.chart (c : Choices X T K) (hG : IsConnectedReductive X.G)
    (p : Presented T.theta.asIso) : X.TestChart T K := by
  refine ⟨?_, c.theta, c.compact, c.level, ?_, ?_⟩
  · apply bot_unique
    intro z hz
    exact Subgroup.mem_bot.mpr ((p.inverts hG).fixed hG z (c.positive hz)
      ((c.theta z).symm.trans (X.D.fixed ⟨z, hz⟩)))
  · have hi (k) : infiniteAut F T.theta k ∈ X.D.K ↔ k ∈ X.D.K := by
      rw [← c.compact, c.invariant]
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨_, (hi k).mpr k.property⟩, ?_⟩
      exact ((c.theta _).trans ((adelicAutFactors F T.theta).2.2.2 _)).symm
    · rintro ⟨k, rfl⟩
      obtain ⟨y, hy⟩ := (infiniteAut F T.theta).surjective k.val
      refine ⟨⟨y, (hi y).mp (hy.symm ▸ k.property)⟩, ?_⟩
      exact ((c.theta _).trans ((adelicAutFactors F T.theta).2.2.2 y)).trans
        (congrArg (ofInfinite F X.G) hy)
  · obtain ⟨φ, hφ⟩ := finite_action T.theta
    exact ⟨φ, fun x => (c.theta _).trans (hφ x)⟩

theorem Choices.inversion (c : Choices X T K) (hG : IsConnectedReductive X.G)
    (p : Presented T.theta.asIso) (z) (hz : z ∈ canonicalSubgroup F X.G) :
    X.D.θ z = z⁻¹ :=
  (c.theta z).trans (p.inverts hG z hz)

theorem Presented.height (p : Presented T.theta.asIso) (M : AdelicDiscreteModel T) :
    Subsingleton M.A :=
  HeckeOrigin.height_zero M (fun z hz =>
    (M.theta z).trans (p.inverts M.induction.hG z hz))

end Langlands.Stabilization.Global.HeckeTwistChart

namespace Langlands.Stabilization.Global
open HeckeTwistChart

/-- Test spaces for the split, even orthogonal and conjugate pinned twists. -/
def HeckeTwistChartStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (T : AdelicTwist F X.G) (K : AdelicLevels F X.G) (M : AdelicDiscreteModel T),
    Presented T.theta.asIso → Choices X T K →
    X.TestChart T K ∧ (∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) ∧
    Subsingleton M.A ∧ X.D.X = ⊥ ∧ (∀ z : X.D.X, X.D.χ z = 1) ∧
    ∃ e : X.D.space ≃ T.Test, (∀ f, (e f).val = f.val) ∧
      ∀ f, ∀ᶠ V : Finset (FinitePlace F) in atTop,
        X.V ⊆ V ∧ f.val ∈ X.Level V ∧ IsUnitOff K.L V (e f).val

end Langlands.Stabilization.Global
