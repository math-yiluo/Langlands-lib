import Langlands.Stabilization.Ordinary.Spectral.RadiusWeights

/-! # Comparing imaginary sizes on the support of matching transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical Manifold ContDiff TensorProduct
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeRegroup
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe r u v w v' w' z

variable {F : Type} [Field F] [NumberField F]

section Charts
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Algebra.HarishChandra
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {N : AdelicSpectralNorms D}

/-- Keep all imaginary representatives in a cocharacter basis witnessing the
spectral norms. The basis may be chosen separately for each group. -/
structure NormChart (N : AdelicSpectralNorms D) where
  n : ℕ
  metric : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)
  points : CanonicalInfinitesimalCharacter F G D.smooth → Set (Fin n → ℝ)
  spec :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G D.smooth
    letI := smoothLieGroup F G D.smooth
    letI : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F D.dim) (InfiniteAdelicGroupPoints F G)
    ∃ (H : LieSubalgebra ℂ L) (b : Module.Basis (Fin n) ℂ H),
      IsSplitCartan H ∧ (∀ i v, IsCocharacterDirection (G := G) v
        (complexifiedTangentCoordinates F D.smooth (b i).val v)) ∧
      ∀ ν : CanonicalInfinitesimalCharacter F G D.smooth,
        (∃ Λ : H →ₗ[ℂ] ℂ, RealReductive.IsHarishChandraParameter H Λ ν) ∧
        (∀ Λ : H →ₗ[ℂ] ℂ, RealReductive.IsHarishChandraParameter H Λ ν →
          N.realSize ν = parameterSize metric (fun i => (Λ (b i)).re) ∧
          N.imaginarySize ν = parameterSize metric (fun i => (Λ (b i)).im)) ∧
        points ν = {y | ∃ Λ : H →ₗ[ℂ] ℂ, RealReductive.IsHarishChandraParameter H Λ ν ∧
          y = fun i => (Λ (b i)).im}

theorem chart_exists (N : AdelicSpectralNorms D) : Nonempty (NormChart N) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G D.smooth
  let := smoothLieGroup F G D.smooth
  let : LieGroup 𝓘(ℝ, smoothModel F D.dim) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨H, n, b, A, hs, hc, hr⟩ := N.spec
  refine ⟨⟨n, A, fun ν => {y | ∃ Λ : H →ₗ[ℂ] ℂ,
    RealReductive.IsHarishChandraParameter H Λ ν ∧ y = fun i => (Λ (b i)).im}, ?_⟩⟩
  exact ⟨H, b, hs, hc, fun ν => ⟨(hr ν).1, (hr ν).2, rfl⟩⟩

theorem NormChart.size (C : NormChart N) {ν} {x} (hx : x ∈ C.points ν) :
    N.imaginarySize ν = parameterSize C.metric x := by
  obtain ⟨_, _, _, _, hr⟩ := C.spec
  rw [(hr ν).2.2] at hx
  obtain ⟨Λ, hΛ, rfl⟩ := hx
  exact ((hr ν).2.1 Λ hΛ).2

private theorem gram_size {n m k : ℕ}
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (B : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (X : Fin k → Fin n → ℝ) (Y : Fin k → Fin m → ℝ)
    (he : ∀ a b, A (X a) ⬝ᵥ A (X b) = B (Y a) ⬝ᵥ B (Y b)) (u : Fin k → ℝ) :
    parameterSize A (∑ a, u a • X a) = parameterSize B (∑ a, u a • Y a) := by
  unfold parameterSize
  apply congrArg Real.sqrt
  simp only [pow_two]
  change A _ ⬝ᵥ A _ = B _ ⬝ᵥ B _
  simp only [map_sum, map_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, he]

variable {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {P : DiscreteSource.{v,w,v',w'} S}

/-- Common coordinates for the imaginary parts related by central restriction.
The columns can be dependent, and the ambient Cartans can have different ranks. -/
structure RestrictionMetric (P : DiscreteSource.{v,w,v',w'} S) (N : AdelicSpectralNorms D) where
  source : NormChart P.norms
  target : NormChart N
  k : ℕ
  X : Fin k → Fin source.n → ℝ
  Y : Fin k → Fin target.n → ℝ
  gram : ∀ a b, source.metric (X a) ⬝ᵥ source.metric (X b) =
    target.metric (Y a) ⬝ᵥ target.metric (Y b)
  related : ∀ ξ ν, P.rows.center.Related ξ ν → ∃ u : Fin k → ℝ,
    (∑ a, u a • X a) ∈ source.points ξ ∧ (∑ a, u a • Y a) ∈ target.points ν

theorem RestrictionMetric.size (C : RestrictionMetric P N) {ξ ν}
    (h : P.rows.center.Related ξ ν) : N.imaginarySize ν = P.norms.imaginarySize ξ := by
  obtain ⟨u, hu, hv⟩ := C.related ξ ν h
  rw [C.source.size hu, C.target.size hv]
  exact (gram_size _ _ _ _ C.gram u).symm

/-- A source infinitesimal trace seen by a matching test has a genuine
destination in the relation, even if `dest` is arbitrary on zero rows. -/
theorem related_on_match (h : P.Inputs N) {V} (hV : ram ⊆ V)
    {f : D.Test} {g : P.twist.Test} (hm : P.tests.IsMatch V f g) {ξ}
    (hne : P.spectrum.traceAt P.stable ξ g ≠ 0) : P.rows.center.Related ξ (P.rows.dest ξ) := by
  by_contra hn
  have hs := ((adelicUnitSum P.spectrum P.norms P.stable h.induction.1 g).2 V
    (h.bounds.places.trans hV) hm.2.1).2.1 ξ
  have hz (c : P.levels.Character V) (i : I) : P.rows.coeff V ξ c i = 0 := by
    by_contra hi
    exact hn (h.bounds.labels V hV ξ c i hi).1
  apply hne
  rw [← hs.2.tsum_eq]
  simp only [fun c => (h.comparison V hV f g hm ξ c).symm, hz, zero_mul, tsum_zero]

theorem RestrictionMetric.on_match (C : RestrictionMetric P N) (h : P.Inputs N)
    {V} (hV : ram ⊆ V) {f : D.Test} {g : P.twist.Test} (hm : P.tests.IsMatch V f g) (t : ℝ) :
    transported P N t g = trace P.spectrum P.norms t P.stable g := by
  change transported P N t g = ∑' ξ : P.norms.imaginarySize ⁻¹' {t}, P.spectrum.traceAt P.stable ξ.val g
  unfold transported
  rw [tsum_subtype _ (fun ξ => P.spectrum.traceAt P.stable ξ g),
    tsum_subtype _ (fun ξ => P.spectrum.traceAt P.stable ξ g)]
  apply tsum_congr
  intro ξ
  by_cases hs : P.spectrum.traceAt P.stable ξ g = 0
  · simp [Set.indicator_apply, hs]
  have he := C.size (related_on_match h hV hm hs)
  simp only [Set.indicator_apply, Set.mem_preimage, Function.comp_apply,
    Set.mem_singleton_iff, he]

end Charts

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A} {i : Idx}
  {P : D.Principal i} [LocallyOfFiniteType (D.X i).G.X.hom] [IsAffineHom (D.X i).G.X.hom]
  {T : AdelicTwist F (D.X i).G} {K : AdelicLevels F (D.X i).G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,z} S} {N : AdelicSpectralNorms T} {d : I → ℂ}

theorem OrdinaryCover.metric_identity {t : ℝ} (C : OrdinaryCover P B N d t)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (hD : D.Inputs)
    (hB : B.Inputs N) (ht : 0 ≤ t)
    (metric : ∀ j, RestrictionMetric (B.source j) N) : Identity B N d t := by
  have hi := (heckeConnected heckeProper D hD i P (fun hn => (hn hq).elim)).1 t ht
  apply (identity_iff hB).mpr
  funext φ
  let X := C.display φ
  apply sub_eq_zero.mp
  rw [X.compare hD hB ht hi]
  refine Finset.sum_eq_zero fun j _ => ?_
  have he : transported (B.source j.val) N t (X.g j) = value B j.val t (X.g j) :=
    (metric j.val).on_match (hB.each j.val)
      (Finset.union_subset X.good ((B.level X.V X.good j.val).mp j.property)) (X.matchTest j) t
  have hw : P.system.iota (X.classes j).val = B.weight j.val :=
    congrArg (fun r : ℚ => (r : ℂ)) ((C.factors φ j).weight C.twist C.reductive (C.cartan j.val))
  simp only [Display.discrepancy, hw, he, sub_self, zero_mul, mul_zero, zero_add]

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius

#check Langlands.Stabilization.Ordinary.Spectral.FixedRadius.NormChart
#check Langlands.Stabilization.Ordinary.Spectral.FixedRadius.RestrictionMetric
