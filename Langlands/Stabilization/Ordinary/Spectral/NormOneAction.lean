import Langlands.Stabilization.Ordinary.Spectral.AdelicAction
import Langlands.Stabilization.Ordinary.Spectral.HeightDescent
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Archimedean multipliers on norm-one tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace Real
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.Stabilization.Ordinary.Spectral.HeightDescent

namespace Langlands.TraceFormula.Ordinary.TestCompacts

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : TestCompacts F G}

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Op" => (M → ℂ) →ₗ[ℂ] (M → ℂ)
local notation "P" => canonicalSubgroup F G
local notation "T₀" => canonicalTorus F G
local notation "B" => intrinsicSubgroup F T₀

private theorem hasLift (D : TestCompacts F G) :
    ∃ l : D.normOne →ₗ[ℂ] D.ordinary.space, D.toNormOne.comp l = LinearMap.id := by
  let _ : Module.Free ℂ D.normOne := Module.Free.of_divisionRing ℂ D.normOne
  exact D.toNormOne.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.toNormOne_surjective)

/-- A linear section of restriction, for transferring operators to the range. -/
def liftNormOne (D : TestCompacts F G) : D.normOne →ₗ[ℂ] D.ordinary.space :=
  (hasLift D).choose

@[simp] theorem toNormOne_liftNormOne (f : D.normOne) : D.toNormOne (D.liftNormOne f) = f :=
  DFunLike.congr_fun (hasLift D).choose_spec f

/-- Apply the ambient operator to a chosen linear lift, then restrict. -/
def PreservesArch.normOneAction {T : Op} (hT : D.PreservesArch T) : Module.End ℂ D.normOne :=
  D.toNormOne.comp (hT.action.comp D.liftNormOne)

variable [LocallyOfFiniteType G.X.hom] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Local scalar law on every extension acting by unitary scalars on the positive split centre.
The scalar is common to the extensions. -/
def ArchScalar (D : TestCompacts F G) (T : Op) (ρ : Representation ℂ H E) (c : ℂ) : Prop :=
  ∀ σ : Representation ℂ A E, (∀ u, Continuous (fun x => σ x u)) →
    (∀ h : H, σ h.val = ρ h) →
    (∀ a : P, ∃ r : ℂ, ‖r‖ = 1 ∧ σ a.val = r • (1 : Module.End ℂ E)) →
    ∀ b p, D.ArchAt b p → ∀ u : E,
      (∫ a : M, T p a • σ (ofInfinite F G a) u ∂Measure.haar) =
        c • ∫ a : M, p a • σ (ofInfinite F G a) u ∂Measure.haar

section Coordinates
variable (hG : IsConnectedReductive G) {I : Type} [Fintype I]
  (e : (canonicalTorus F G).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

local notation "V" => EuclideanSpace ℝ I
local notation "L" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)
local notation "C" => ContinuousMulEquiv.symm (positiveLogCoordinateEquiv F T₀ I e)
local notation "d" => intrinsicNormOneDecomposition F G hG

private def positiveCoordinates : V ≃ₜ B where
  toFun v := C (Multiplicative.ofAdd (L v))
  invFun a := (L).symm ((C).symm a).toAdd
  left_inv v := by simp
  right_inv a := (C).apply_symm_apply a
  continuous_toFun := (C).continuous.comp (L).continuous
  continuous_invFun := (L).symm.continuous.comp (C).symm.continuous

private def heightChart : Chart V H A where
  toHomeomorph := ((positiveCoordinates e).prodCongr (Homeomorph.refl H)).trans (d).toHomeomorph
  mul v h w k := by
    let a (t : V) := C (Multiplicative.ofAdd (L t))
    have ha : a (v + w) = a v * a w := by
      unfold a
      rw [map_add, ofAdd_add, map_mul]
    change d (a (v + w), h * k) = d (a v, h) * d (a w, k)
    rw [ha]
    exact map_mul d (a v, h) (a w, k)

private theorem heightChart_zero (h : H) : (heightChart hG e).toHomeomorph (0,h) = h.val := by
  change positivePointMap F G T₀ (canonicalComponent F G) (C (Multiplicative.ofAdd (L 0))) *
    h.val = h.val
  simp

private theorem heightChart_centre (a : P) :
    ∃ v : V, (heightChart hG e).toHomeomorph (v,1) = a.val := by
  obtain ⟨b,hb⟩ := (positiveCentreEquiv F G hG).surjective a
  obtain ⟨v,hv⟩ := (positiveCoordinates e).surjective b
  refine ⟨v, ?_⟩
  change (positiveCentreEquiv F G hG (positiveCoordinates e v)).val * (1 : H).val = a.val
  rw [hv, hb, Subgroup.coe_one, mul_one]

local notation "j" => heightChart hG e

private theorem twist_restrict (ρ : Representation ℂ H E) (ξ : V) (h : H) :
    (j).twist ρ ξ h.val = ρ h := by
  rw [← heightChart_zero hG e h]
  simp [Chart.twist]

private theorem twist_centre (ρ : Representation ℂ H E) (ξ : V) (a : P) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ (j).twist ρ ξ a.val = r • (1 : Module.End ℂ E) := by
  obtain ⟨v,hv⟩ := heightChart_centre hG e a
  refine ⟨_, Complex.norm_exp_ofReal_mul_I (-2 * π * ⟪v, ξ⟫), ?_⟩
  rw [← hv]
  simp [Chart.twist]

end Coordinates

variable [CompleteSpace E] {T : (InfiniteAdelicGroupPoints F G → ℂ) →ₗ[ℂ]
  (InfiniteAdelicGroupPoints F G → ℂ)} {c : ℂ}

/-- The norm-one integrated operator of the ambient transform has the required
scalar even when the original test is an arbitrary ambient lift. -/
theorem PreservesArch.integral_restrict (hT : D.PreservesArch T) (hG : IsConnectedReductive G)
    {ρ : Representation ℂ H E}
    (m : Measure H) [m.IsHaarMeasure] (hc : ∀ u, Continuous (fun h => ρ h u))
    (hs : D.ArchScalar T ρ c) (f : D.ordinary.space) (u : E) :
    (∫ h, (D.toNormOne (hT.action f)).val h • ρ h u ∂m) =
      c • ∫ h, (D.toNormOne f).val h • ρ h u ∂m := by
  obtain ⟨I, hI, ⟨e⟩⟩ : IsSplitTorus (T₀).toGrp :=
    (isSplitComponent_canonicalComponent F G).1.1.1
  let _ := Fintype.ofFinite I
  let q := heightChart hG e
  let ν := ((volume : Measure (EuclideanSpace ℝ I)).prod m).map q.toHomeomorph
  have : ν.IsHaarMeasure := q.haar m
  have ht (ξ : EuclideanSpace ℝ I) :
      (∫ x, (hT.action f).val x • q.twist ρ ξ x u ∂ν) =
        c • ∫ x, f.val x • q.twist ρ ξ x u ∂ν := by
    have hcont := fun w => q.continuous_twist ρ ξ w (hc w)
    exact hT.integral ν (q.twist ρ ξ) hcont c
      (hs _ hcont (twist_restrict hG e ρ ξ) (twist_centre hG e ρ ξ)) f u
  have hz := q.integral m ρ u (hc u) f.val (hT.action f).val
    (D.isTest f).1.1 (D.isTest f).2.1 (D.isTest _).1.1 (D.isTest _).2.1 c ht
  simpa only [q, heightChart_zero, toNormOne_apply] using hz

/-- The linear action on norm-one tests satisfies the integrated scalar law. -/
theorem PreservesArch.integral_normOneAction (hT : D.PreservesArch T) (hG : IsConnectedReductive G)
    {ρ : Representation ℂ H E}
    (m : Measure H) [m.IsHaarMeasure] (hc : ∀ u, Continuous (fun h => ρ h u))
    (hs : D.ArchScalar T ρ c) (f : D.normOne) (u : E) :
    (∫ h, (hT.normOneAction f).val h • ρ h u ∂m) = c • ∫ h, f.val h • ρ h u ∂m := by
  have he := hT.integral_restrict hG m hc hs (D.liftNormOne f) u
  rw [toNormOne_liftNormOne] at he
  exact he

end Langlands.TraceFormula.Ordinary.TestCompacts
