import Langlands.Endoscopy.Weighted.FacetRadicalTest
import Langlands.Endoscopy.Weighted.FacetWeightSplit
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # A translated parabolic integral as a face average -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] [μ.InnerRegular]

private theorem right_integral (K : Subgroup G) (ho : IsOpen (K : Set G))
    (hm : μ (K : Set G) = 1) {n : G} (hn : n ∈ K) (f : G → ℂ) :
    (∫ x, f (x * n) ∂μ) = ∫ x, f x ∂μ := by
  have he : (fun x => x * n) ⁻¹' (K : Set G) = (K : Set G) := by
    ext x
    exact K.mul_mem_cancel_right hn
  have hmap : μ.map (· * n) = μ := by
    have h := Measure.map_right_mul_eq_modularCharacterFun_smul μ n
    have h' := congrArg (fun ν : Measure G => ν (K : Set G)) h
    rw [Measure.map_apply (measurable_id'.mul_const n) ho.measurableSet, he, hm,
      Measure.smul_apply, hm] at h'
    have hmod : Measure.modularCharacterFun n = 1 := by simpa using h'.symm
    rw [h, hmod, one_smul]
  have h := integral_map_equiv (μ := μ) (Homeomorph.mulRight n).toMeasurableEquiv f
  change (∫ x, f x ∂μ.map (· * n)) = _ at h
  rw [hmap] at h
  exact h.symm

private theorem conjugate_integral (K : Subgroup G) (ho : IsOpen (K : Set G))
    (hm : μ (K : Set G) = 1) {n : G} (hn : n ∈ K)
    {A B : Subgroup G} (hA : IsOpen (A : Set G)) (hB : IsOpen (B : Set G))
    (hc : ∀ y, y ∈ B ↔ n⁻¹ * y * n ∈ A) (f g : G → ℂ)
    (hf : ∀ y ∈ B, f (n⁻¹ * y * n) = g y) :
    (∫ x in (A : Set G), f x ∂μ) = ∫ y in (B : Set G), g y ∂μ := by
  rw [← integral_indicator hA.measurableSet, ← integral_indicator hB.measurableSet,
    ← right_integral μ K ho hm hn, ← integral_mul_left_eq_self _ n⁻¹]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr ((hc y).mp hy)),
      Set.indicator_of_mem (SetLike.mem_coe.mpr hy), hf y hy]
  rw [Set.indicator_of_notMem (show n⁻¹ * y * n ∉ (A : Set G) from mt (hc y).mpr hy),
    Set.indicator_of_notMem (show y ∉ (B : Set G) from hy)]

end Haar

open scoped CategoryTheory.MonObj

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {s : Transport T k} {v₀ v v' : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

/-- The height multiplier and the action on the moved grade precede
descent of the test along the radical. -/
def Transport.movedTest (t : Transport R k) (s : Transport T k) (h : T ⊆ R)
    (w : D.X →ₗ[ℤ] ℤ) (c : ℕ) [Finite (t.grade v' d)]
    (χ : t.flat e T → ℂ) (ψ : t.grade v' d → ℂ)
    (H : t.flat e T) (σ : Equiv.Perm (t.grade v' d)) (p : s.grade v' d) : ℂ :=
  χ H * t.radicalTest s h w v' d c (fun a => ψ (σ⁻¹ a)) p

namespace Inherited.Parabolic

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Z' : Residual t v'} {U : Y.At Z} {D₁ : Y.At Z'}
  {J : Y.Parabolic T q} {w : D.X →ₗ[ℤ] ℤ} {c : ℕ}
  {n : rationalPoints Y.C.G} {φ : t.grade v d → ℂ} {ψ : t.grade v' d → ℂ}

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance lc : LocallyCompactSpace (rationalPoints Y.C.G) :=
  rationalPoint_locallyCompactSpace F Y.C.G
private local instance qm (H : Subgroup (rationalPoints J.L.G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance rm : MeasurableSpace (t.relative e S T) := borel _
private local instance rb : BorelSpace (t.relative e S T) := ⟨rfl⟩

variable [FiniteDimensional ℝ V] (M : J.RadicalMeasure D₁ w d c) (hr : RadicalIntegralStatement.{i,x,y,r,u})
    (hw : ∀ a : T, w (D.datum.root a) = 0)
    (L : J.Slice s v' d) [∀ q, Finite (t.grade v' q)] [Finite (s.grade v' d)]
    (hn : U.Moves D₁ n φ ψ)
    (z : RationalLie.Space Y.M.G) (hz : Y.M.RegularIn R z)
    (hl : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (m : OrbitMeasure J.model (J.point z)) (du : Measure (rationalPoints J.U))
    [du.IsHaarMeasure] (χ : t.flat e T → ℂ)
    (hu : ∀ b g a, J.weight z hl (J.unipotent b * g) a = J.weight z hl g a)

include M hr hw hn hz hu in
private theorem moved_point (y : D₁.compact.K) :
    let x := n⁻¹ * y.val * n
    (lieDiscriminantFactor F (Lie.targetMapLinear Y.i F z) : ℂ) / J.radicalMass U n du *
        (∫ a, ∫ b, J.test z (Y.f.inflate (U.compact.range_eq d) φ) (J.unipotent b * n * x) a *
          J.weight z hl (J.unipotent b * n * x) a * χ (J.heightVector (n * x))
            ∂du ∂m.ν) =
      L.shifted z hl m y.val
        (t.movedTest s J.sub w c χ ψ (J.heightVector y.val) (D₁.action d y)) := by
  intro x
  have hy : y.val * n = n * x := by simp [x, mul_assoc]
  have he : J.heightVector (n * x) = J.heightVector y.val := by
    apply J.height.1
    rw [J.eval_heightVector, J.eval_heightVector, ← hy,
      J.Q.height_mul_of_mem_integralPoints _ hn.integral]
  have hw' (b : rationalPoints J.U) (a : LeftQuotient (J.centralizer z)) :
      J.weight z hl (J.unipotent b * n * x) a = J.weight z hl y.val a := by
    rw [mul_assoc, hu, ← hy]
    induction a using Quotient.inductionOn with
    | _ l => rw [J.weight_mk, J.weight_mk, ← mul_assoc, J.faceWeight_integral _ hn.integral]
  rw [J.radicalMass_moves hn, Slice.shifted, weightedLieIntegral, arthurIntegral,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  simp_rw [J.test_moves hn z a x y hy, hw', he]
  rw [integral_mul_const, integral_mul_const, ← mul_assoc, ← mul_assoc,
    (M.integral_test hr hw L z hz du (fun p => ψ ((D₁.action d y)⁻¹ p)) a).2]
  unfold arthurIntegrand
  induction a using Quotient.inductionOn with
  | _ l =>
    change _ * L.b.inflate L.range_eq (t.radicalTest s J.sub w v' d c
      (fun p => ψ ((D₁.action d y)⁻¹ p))) (l⁻¹ • J.point z) *
      (J.weight z hl y.val (Quotient.mk _ l) : ℂ) * χ (J.heightVector y.val) =
      _ * ((J.weight z hl y.val (Quotient.mk _ l) : ℂ) *
        L.b.inflate L.range_eq
          (t.movedTest s J.sub w c χ ψ (J.heightVector y.val) (D₁.action d y))
          (l⁻¹ • J.point z))
    unfold Chart.Coordinates.inflate Transport.movedTest
    split <;> ring

include M hr hw hn hz hu in
theorem RadicalMeasure.integral_eq_slice :
    D₁.volume⁻¹ • J.integral z hl m du U n χ φ =
      L.integral z hl m D₁ (At.Inclusion.refl D₁) (t.movedTest s J.sub w c χ ψ) := by
  classical
  unfold integral Slice.integral
  dsimp only
  rw [← integral_const_mul, At.Inclusion.action_refl]
  congr 1
  haveI : SecondCountableTopology (rationalPoints Y.C.G) :=
    rationalPoint_secondCountableTopology F Y.C.G
  haveI : (RationalLie.groupHaar Y.base.model).InnerRegular := by
    unfold RationalLie.groupHaar
    infer_instance
  refine conjugate_integral (RationalLie.groupHaar Y.base.model) Y.base.model.integralPoints
    Y.base.model.isOpen_integralPoints_localField (RationalLie.groupHaar_self _)
    hn.integral U.compact.isOpen D₁.compact.isOpen hn.group _ _ ?_
  intro y hy
  rw [dite_eq_left hy]
  exact moved_point M hr hw L hn z hz hl m du χ hu ⟨y, hy⟩

end Inherited.Parabolic
end Langlands.Endoscopy.Weighted.Facet
