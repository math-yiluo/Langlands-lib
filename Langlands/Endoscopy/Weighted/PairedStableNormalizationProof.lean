import Langlands.Endoscopy.Weighted.PairedStableNormalization
import Langlands.Endoscopy.Weighted.PairedReductionHaarProof
import Langlands.Endoscopy.Weighted.TorusLieMeasureProof
import Langlands.Endoscopy.Weighted.StableMeasureProof

/-! # Changing both centralizer measures in the stable recursions -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

namespace TorusLieTower

universe u v w i j k s t

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
  (D : TorusLieTower.{u,v,w,i,j,k,s,t} T)
  {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp)

private theorem measures (x : D.Index) :
    letI := D.hausdorff x
    letI := D.regular x
    letI := D.right x
    TorusLieMeasureStatement (D.data x) e hT (D.ident x) := by
  let := D.hausdorff x
  let := D.regular x
  let := D.right x
  exact torusLieMeasure (D.data x) e hT (D.ident x)

include e hT in
theorem evaluates_unique (dt : pointMeasure T) :
    letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
    letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
    dt.IsHaarMeasure → ∃! z, D.Evaluates dt z := by
  intro hdt
  have h (x : D.Index) := (D.measures e hT x).1 dt hdt
  let m := fun x => (h x).choose
  refine ⟨LieSumData.stableValue D.tower D.data m, ⟨m, fun x => (h x).choose_spec.1,
    fun _ => rfl⟩, ?_⟩
  rintro z ⟨n, hn, hz⟩
  have heq : n = m := funext fun x => (h x).choose_spec.2 _ (hn x)
  subst n
  exact funext hz

include e hT in
theorem evaluates_scale {a : ℝ≥0} (ha : 0 < a) {dt : pointMeasure T}
    {z y : D.Index → ℂ} (hz : D.Evaluates dt z) (hy : D.Evaluates (a • dt) y) :
    ∀ x, y x = (a : ℂ)⁻¹ * z x := by
  obtain ⟨m, hm, hzm⟩ := hz
  obtain ⟨n, hn, hyn⟩ := hy
  have hs (x : D.Index) := ((D.measures e hT x).2.2 a ha dt (m x) (n x) (hm x) (hn x)).1
  intro x
  rw [hyn, hzm]
  exact (stableMeasure (F := F) a ha).2 D.tower D.data m n hs x

end TorusLieTower

/-- The reduction measures on the two tori match and give reference vectors of stable values;
every matching pair rescales both vectors by one common inverse factor. The universe parameters
are listed explicitly, in the order of those of `PairedStableNormalizationStatement`, so that the
type of this theorem is that statement with its own universe parameters. -/
theorem pairedStableNormalization.{u, u_1, u_10, u_11, u_12, u_13, u_14, u_15, u_16, u_17, u_18,
      u_19, u_2, u_20, u_3, u_4, u_5, u_6, u_7, u_8, u_9}
    {A : BasedDatum.{u_1, u_2, u_3}} {B : BasedDatum.{u_4, u_5, u_6}} (ψ : Isogeny A B)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (D : TorusLieTower.{u, u_7, u_8, u_9, u_10, u_11, u_12, u_13} T)
    (E : TorusLieTower.{u, u_14, u_15, u_16, u_17, u_18, u_19, u_20} U) :
    PairedStableNormalizationStatement ψ e d hT hU D E := by
  intro hp hc
  obtain ⟨dt₀, hdt₀, _⟩ := (reductionHaar e hT).2.1
  obtain ⟨du₀, hdu₀, _⟩ := (reductionHaar d hU).2.1
  obtain ⟨z₀, hz₀, _⟩ := D.evaluates_unique e hT dt₀ hdt₀.1
  obtain ⟨y₀, hy₀, _⟩ := E.evaluates_unique d hU du₀ hdu₀.1
  obtain ⟨hpair, hscale⟩ := (pairedReductionHaar ψ e d hT hU hp hc).2.2.2.2 dt₀ du₀ hdt₀ hdu₀
  refine ⟨D.evaluates_unique e hT, E.evaluates_unique d hU,
    dt₀, du₀, z₀, y₀, hdt₀, hdu₀, hpair, hz₀, hy₀, ?_⟩
  intro dt du z y h hzt hyu
  obtain ⟨a, ha, rfl, rfl⟩ := hscale dt du h
  have hz := D.evaluates_scale e hT ha hz₀ hzt
  have hy := E.evaluates_scale d hU ha hy₀ hyu
  refine ⟨a, ha, rfl, rfl, hz, hy, ?_⟩
  intro x x' C
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hz, hy, mul_left_comm C, mul_right_inj' (inv_ne_zero ha')]

end Langlands.Endoscopy.Weighted
