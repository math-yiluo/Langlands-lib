import Langlands.Geometry.Building.TorusFiltration.Construction
import Langlands.Geometry.Building.TorusFiltration.GeometricPrincipalUnits
import Langlands.GroupScheme.Torus.InducedEmbedding
import Langlands.GroupScheme.Torus.InducedProducts
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # Principal-unit parts of lifts through an induced norm -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme
open Langlands.LocalField Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open scoped BigOperators CategoryTheory.MonObj NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "Osep" => sepClosureIntegers F

section Factors

variable (E : IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [FiniteDimensional (inertiaFixedField F) E] [IsGalois (inertiaFixedField F) E]
  (I : Type u) [Fintype I] [DecidableEq I]

local instance normFactorAlgebra : Algebra K (I → E) := Pi.algebra _ _

local instance normFactorModule : Module K (I → E) := Algebra.toModule

local instance normFactorFinite : Module.Finite K (I → E) := Module.Finite.pi

local instance normFactorProjective : Module.Projective K (I → E) :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K _)

local instance normFractionModule : Module O K := Algebra.toModule

local instance normIntegralFactorProjective : Module.Projective O (I → ConnectedImage.integers F E) :=
  Module.Projective.of_free

local notation "C" => (I → ConnectedImage.integers F E)
local notation "S" => WeilGm.commGroupScheme (CommRingCat.of K) (I → E)
local notation "W" => ConnectedImage.model F E I

local instance normFactorSectionsGroup : Group (W).integralSections :=
  inferInstanceAs (Group (rationalPoints (WeilGm.groupScheme (CommRingCat.of O) C)))

local instance normFactorSectionsOne : One (W).integralSections :=
  (normFactorSectionsGroup F E I).toOne

local instance normFactorSectionsOfNat : OfNat (W).integralSections 1 :=
  ⟨@One.one _ (normFactorSectionsOne F E I)⟩

private theorem normSource_integralCoordinate (u : (W).integralSections) (i : I) :
    (WeilGm.rationalUnitsEquiv K (I → E) ((W).integralPointMap u) : I → E) i =
      ((WeilGm.sectionUnitsEquiv (CommRingCat.of O) C u : C) i : E) := by
  let v : C := WeilGm.sectionUnitsEquiv (CommRingCat.of O) C u
  have h := WeilGm.rationalUnitsEquiv_integralPointMap O K C (I → E)
    (ConnectedImage.piTensorEquiv F E I) u
  have hcoord := congrArg (fun w : I → E => w i) h
  have ht := ConnectedImage.piTensorEquiv_tmul F E I 1 v i
  have hm : algebraMap K E 1 * (v i : E) = (v i : E) := by rw [map_one, one_mul]
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact hcoord.trans (ht.trans hm)

private theorem normSource_sections_decompose (x : (W).integralSections) :
    ∃ (m : ℕ) (u t : (W).integralSections) (r : ℝ≥0),
      IsUnit (m : Osep) ∧ t ^ m = 1 ∧ x = u * t ∧ 0 < r ∧ r < 1 ∧
        (W).integralPointMap u ∈ localGeometricCharacterCongruence F (S) r := by
  let c : (W).integralSections ≃* (∀ _ : I, (ConnectedImage.integers F E)ˣ) :=
    (WeilGm.sectionUnitsEquiv (CommRingCat.of O) C).trans
      (MulEquiv.piUnits (M := fun _ : I => ConnectedImage.integers F E))
  let w := c x
  choose b t m hw ht hm hb using fun i : I => exists_principal_and_torsion F E (w i)
  let n := ∏ i, m i
  let u : (W).integralSections := c.symm b
  let z : (W).integralSections := c.symm t
  have htprod : t ^ n = 1 := by
    funext i
    obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    change t i ^ n = 1
    rw [show n = m i * a from ha, pow_mul, ht i, one_pow]
  have hz : z ^ n = 1 := c.injective <| calc
    c (z ^ n) = c z ^ n := map_pow c z n
    _ = t ^ n := congrArg (· ^ n) (c.apply_symm_apply t)
    _ = 1 := htprod
    _ = c 1 := (map_one c).symm
  have hn : IsUnit (n : Osep) := by
    simp only [n, Nat.cast_prod]
    exact IsUnit.prod_univ_iff.mpr hm
  have hdecomp : x = u * z := c.injective <| calc
    c x = b * t := funext hw
    _ = c u * c z := congrArg₂ (· * ·) (c.apply_symm_apply b).symm (c.apply_symm_apply t).symm
    _ = c (u * z) := (map_mul c u z).symm
  let f (i : I) : WithTop ℝ := ν (((b i : ConnectedImage.integers F E) : E) - 1 : Ω)
  let δ := (Finset.univ : Finset I).inf f
  have hδ : 0 < δ :=
    (Finset.lt_inf_iff (by simp : (0 : WithTop ℝ) < ⊤)).mpr fun i _ => hb i
  obtain ⟨a, ha, haδ⟩ : ∃ a : ℝ, 0 < a ∧ (a : WithTop ℝ) ≤ δ := by
    rcases eq_or_ne δ ⊤ with he | he
    · exact ⟨1, one_pos, he ▸ le_top⟩
    · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp he
      exact ⟨v, WithTop.coe_lt_coe.mp (hv ▸ hδ), hv ▸ le_rfl⟩
  let r : ℝ≥0 := min ⟨a, ha.le⟩ (1 / 2)
  have hr : 0 < r := lt_min ha (by norm_num)
  have hr₁ : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨n, u, z, r, hn, hz, hdecomp, hr, hr₁, ?_⟩
  apply (InducedTorusShallow.mem_geometricCharacterCongruence_iff F (fun _ : I => E) r hr _).mpr
  intro i
  have hcu : c u = b := c.apply_symm_apply b
  have huv := congrArg (fun w : ∀ _ : I, (ConnectedImage.integers F E)ˣ =>
    ((w i : ConnectedImage.integers F E) : E)) hcu
  dsimp only [c, MulEquiv.trans_apply, MulEquiv.piUnits, MulEquiv.coe_mk, Equiv.coe_fn_mk] at huv
  have hcoord : (WeilGm.rationalUnitsEquiv K (I → E) ((W).integralPointMap u) : I → E) i =
      ((b i : ConnectedImage.integers F E) : E) := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances
        exact (normSource_integralCoordinate F E I u i).trans huv
  have hri : ((r : ℝ) : WithTop ℝ) ≤ f i :=
    (show ((r : ℝ) : WithTop ℝ) ≤ (a : WithTop ℝ) by
      exact_mod_cast (min_le_left (⟨a, ha.le⟩ : ℝ≥0) (1 / 2))).trans
        (haδ.trans (Finset.inf_le (Finset.mem_univ i)))
  have hvaluation := congrArg (fun v : E => ((r : ℝ) : WithTop ℝ) ≤ ν ((v : Ω) - 1)) hcoord
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact Eq.mpr hvaluation hri

end Factors

/-- The bounded norm source of the connected Néron point group can be chosen
induced. Every integral lift decomposes into a positive-depth point and a
torsion point of order a unit in the separable valuation ring. -/
theorem exists_induced_normCover_decomposed
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] (hT : IsTorus T.toGrp) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of K)))
      (_hS : IsInducedTorus S) (n : S ⟶ T) (W : IntegralModel O K S.toGrp),
      W.IsSmooth ∧
      W.integralPoints.map (rationalPoints.map (CommGroupScheme.groupHom n)) =
        (connectedNeronModel F T hT).integralPoints ∧
      ∀ x : W.integralSections, ∃ (m : ℕ) (u t : W.integralSections) (r : ℝ≥0),
        IsUnit (m : Osep) ∧ t ^ m = 1 ∧ x = u * t ∧ 0 < r ∧ r < 1 ∧
          W.integralPointMap u ∈ localGeometricCharacterCongruence F S r := by
  classical
  let L := localTorusSplittingData F T hT
  obtain ⟨I, hI, ⟨σ⟩⟩ := L.splits
  let : Fintype I := Fintype.ofFinite I
  let : Algebra K (I → L.L) := Pi.algebra _ _
  let : Module K (I → L.L) := Algebra.toModule
  let : Module.Finite K (I → L.L) := Module.Finite.pi
  let : Module.Projective K (I → L.L) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace K _)
  let S := WeilGm.commGroupScheme (CommRingCat.of K) (I → L.L)
  have hS : IsInducedTorus S := WeilGm.isInducedTorus_pi_of_finite_separable K (fun _ : I => L.L)
  let T_L := baseChanged K L.L T.toGrp
  let : IsAffineHom T_L.X.hom := L.splits.isAffineHom
  let : IsAffine T_L.X.left := isAffine_of_isAffineHom T_L.X.hom
  let : Smooth T_L.X.hom := L.splits.smooth
  let : LocallyOfFiniteType T_L.X.hom := inferInstance
  let : Module.Projective O (I → ConnectedImage.integers F L.L) := Module.Projective.of_free
  let W := ConnectedImage.model F L.L I
  let n : S ⟶ T := Additive.ofMul (ConnectedImage.normMap F L.L I T σ)
  refine ⟨S, hS, n, W, WeilGm.integralModel_isSmooth O K _ _ (ConnectedImage.piTensorEquiv F L.L I), ?_, ?_⟩
  · have hmap := ConnectedImage.map_model_integralPoints F L.L I T σ
    have hneron := (connectedNeronModel_integralPoints F T hT).trans
      (localTorusFiltration_zero F L.L T hT L.splits)
    exact hmap.trans hneron.symm
  · set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact normSource_sections_decompose F L.L I

end Langlands.Geometry.Building
