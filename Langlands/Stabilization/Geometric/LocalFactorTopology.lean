import Langlands.Stabilization.Geometric.LocalFactorBounds
import Langlands.TraceFormula.Ordinary.ComponentLocal
import Langlands.Representation.Plancherel.RationalNormKernelTopology

/-! # Topology and the height chart of a factor at a finite place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.AlgebraicGeometry.PointTopology Langlands.Endoscopy Langlands.Plancherel
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped CategoryTheory.MonObj Pointwise

universe u w t

namespace Langlands.Stabilization.Geometric

section LocalField

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The `p`-adic height is locally constant on the rational points of an affine group of
finite type over a nonarchimedean local field. -/
theorem isLocallyConstant_padicHeight (M : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] :
    @IsLocallyConstant _ _ (rationalPointTopology k M.X) (padicHeight M) := by
  let : TopologicalSpace (rationalPoints M) := rationalPointTopology k M.X
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (isLocallyConstant_rationalValuationImageProjection M) g] with h he
  refine DFunLike.ext _ _ fun χ => ?_
  change (localHeight M h).toAdd χ = (localHeight M g).toAdd χ
  rw [localHeight_apply, localHeight_apply, rationalNormLogarithm_eq_intValuation,
    rationalNormLogarithm_eq_intValuation]
  exact congrArg (fun a : rationalDiscreteValuationImage M =>
    -Real.log (LocalField.residueCardinality k : ℝ) *
      (((a : ↥(rationalCharacterValuationImage M)).val.toAdd χ : ℤ) : ℝ)) he

end LocalField

namespace GlobalKGroup

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] (R : GlobalKGroup F) (i : R.Index)
  {G : GroupScheme (Spec (CommRingCat.of F))} (j : (R.component i).G ⟶ G) (v : FinitePlace F)

private local instance : ValuativeRel (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField
private local instance : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField
private local instance : IsTopologicalRing (AtPlace F (.inr v)) :=
  inferInstanceAs (IsTopologicalRing (FiniteCompletion F v))

local notation "bv" => (algebraBaseMap F (FiniteCompletion F v))
local notation "Gv" => (Functor.obj (GroupScheme.baseChange bv) G)
local notation "jv" => (CategoryTheory.Functor.map (GroupScheme.baseChange bv) j)
set_option quotPrecheck false in
local notation "Xv" => (R.factorPoints i (Sum.inr v))
set_option quotPrecheck false in
local notation "Hv" => (RealCharacterDual (FiniteCompletion F v)
  (Functor.obj (GroupScheme.baseChange bv) (R.component i).G))

theorem factorPoints_isTopologicalGroup : IsTopologicalGroup Xv :=
  RationalTest.component_group (F := AtPlace F (.inr v)) _

theorem factorPoints_t2Space : T2Space Xv :=
  haveI := Langlands.BruhatTits.localField_t2Space (AtPlace F (.inr v))
  RationalTest.component_hausdorff (F := AtPlace F (.inr v)) _

theorem factorPoints_locallyCompactSpace : LocallyCompactSpace Xv :=
  haveI := Langlands.BruhatTits.localField_t2Space (AtPlace F (.inr v))
  RationalTest.component_locallyCompact (F := AtPlace F (.inr v)) _

theorem factorPoints_totallyDisconnectedSpace : TotallyDisconnectedSpace Xv :=
  RationalTest.component_disconnected (F := AtPlace F (.inr v)) _

/-- The full p-adic height of the factor is locally constant. -/
theorem isLocallyConstant_factorHeight : IsLocallyConstant (R.factorHeight i v) := by
  let C := (R.localGroup (.inr v)).component ((R.localization (.inr v)).index i)
  let e := ((R.localization (.inr v)).component i).iso
  have : IsAffine C.G.X.left := RationalTest.component_affine C
  have : LocallyOfFiniteType C.G.X.hom := RationalTest.component_finiteType C
  have h := isLocallyConstant_padicHeight (k := AtPlace F (.inr v)) C.G
  rw [IsLocallyConstant.iff_eventually_eq] at h ⊢
  intro g
  filter_upwards [h g] with x hx
  refine DFunLike.ext _ _ fun χ => ?_
  change (Endoscopy.localHeight _ (rationalPoints.map e.inv x)).toAdd χ =
    (Endoscopy.localHeight _ (rationalPoints.map e.inv g)).toAdd χ
  rw [← Endoscopy.localHeight_restrict e.inv x χ, ← Endoscopy.localHeight_restrict e.inv g χ]
  exact DFunLike.congr_fun hx (characterRestrict e.inv χ)

/-- The height chart of the factor at a finite place: its height is the full p-adic height. -/
def factorHeightChart : HeightChart Xv Hv :=
  R.factorChart i v (R.isLocallyConstant_factorHeight i v)

theorem factorHeightChart_height (g : Xv) :
    (R.factorHeightChart i v).height g = R.factorHeight i v g :=
  R.factorChart_height i v _ g

attribute [local instance] factorPoints_isTopologicalGroup factorPoints_t2Space
  factorPoints_locallyCompactSpace factorPoints_totallyDisconnectedSpace

/-- `exists_linear_representatives` for the height chart of the factor. -/
theorem exists_factorLinear_representatives {Idx : Type w}
    (O : OrbitalChart (R.factorHeightChart i v) Idx) (Z : Subgroup Xv) (ζ : Z →* Circle)
    {H : Type t} [AddCommGroup H] [Module ℂ H] (ε : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (hε : ∀ f, ∃ S : Set (RealCharacterDual (FiniteCompletion F v) Gv), IsCompact S ∧
      ∀ k, (∀ z : Z, ambientHeight jv
          (O.ht k + (R.factorHeightChart i v).linear (Additive.ofMul z.val)) ∉ S) →
        (centralTests O Z ζ).eval k (ε f) = 0) :
    ∃ r : H →ₗ[ℂ] centralAc (R.factorHeightChart i v) Z ζ,
      (∀ f, (centralTests O Z ζ).classOf (r f) = ε f) ∧
      ∀ f, (r f).val.val ∈ R.finiteSupportSubmodule i j v Z ζ :=
  R.exists_linear_representatives i j v (R.factorHeightChart_height i v) O Z ζ ε hε

/-- `exists_linear_corrected_representatives` for the height chart of the factor. -/
theorem exists_factorLinear_corrected_representatives {Z : Subgroup Xv} {ζ : Z →* Circle}
    {Idx : Type w} [SMul Z Idx] (O : OrbitalChart (R.factorHeightChart i v) Idx)
    (hZ : IsCentralTranslation O Z ζ) {S : Set Idx}
    (hS : ∀ k, ∃ (z : Z) (l : Idx), l ∈ S ∧ z • l = k) {H : Type t} [AddCommGroup H]
    [Module ℂ H] (ε κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (hε : ∀ f, ε f + κ f ∈ LinearMap.range (centralCompactToCentral O hZ hS)) :
    ∃ r : H →ₗ[ℂ] centralCompact (R.factorHeightChart i v) Z ζ,
      (∀ f, (centralTests O Z ζ).classOf
        (Submodule.inclusion (centralCompact_le_centralAc (R.factorHeightChart i v) Z ζ)
          (r f)) = ε f + κ f) ∧
      ∀ f, (r f).val.val ∈ R.finiteSupportSubmodule i j v Z ζ :=
  R.exists_linear_corrected_representatives i j v (R.factorHeightChart_height i v) O hZ hS ε κ hε

end GlobalKGroup

end Langlands.Stabilization.Geometric
