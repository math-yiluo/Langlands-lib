import Langlands.Stabilization.Local.CompactPhiHeight
import Langlands.Stabilization.Local.CompactPhiProof
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.Stabilization.Local.OrbitalExtensionProof

/-! # The multiplier identity from the imaginary twist criterion -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.CompactSpectrum
open BaseChange HarmonicAnalysis Chamber Spectral

universe u v w t r s a z

variable {M : Type u} [Group M] [TopologicalSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w}
    {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G]
    {I : Type s} {S : CompactSpectrum.{u,v,w,t,r,s} O G I}
    {E : Type a} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {C : HeightChart G Λ} {A : HeightChart M Λ} {p : B → Λ}
    {lift : ∀ i, RealTorus Λ → (S.family i).Parameter}

theorem WeightedTwists.eigen (h : S.WeightedTwists C lift)
    (f : SchwartzBruhat G) (y : Λ) (i : I) (μ : (S.family i).Parameter) (ν : RealTorus Λ) :
    (S.family i).compactJ (C.compactCut (HeightChart.point y) f) (lift i ν + μ) =
      phase y ν * (S.family i).compactJ (C.compactCut (HeightChart.point y) f) μ := by
  unfold InducingFamily.compactJ chamberSum
  rw [mul_finsum]
  apply congrArg finsum
  funext x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  let F := (S.family i).J (C.compactCut (HeightChart.point y) f)
  have he (t : (S.family i).Parameter) :
      Spectral.twist (lift i ν + μ) F (contour ((S.family i).ν P) t, 1) =
        phase y ν * Spectral.twist μ F (contour ((S.family i).ν P) t, 1) := by
    have hne := ((S.family i).deep P).nonzero
    have he' := h f y i ν _ (hne (μ + t)) (by rw [translate_contour]; exact hne _)
    rw [translate_contour] at he'
    simpa only [Spectral.twist, translate_contour, add_assoc, F] using he'
  unfold F at he
  simp only [summand, coefficient, stripped, he, mul_div_assoc, integral_const_mul]
  ring

variable [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {dm : Measure M} [dm.IsHaarMeasure] {T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q}

private theorem slice_law (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure]
    [IsProbabilityMeasure σ] (hΛ : FullLattice Λ) (hs : S.Separates)
    (ha : ∀ m, A.height m = p (D.height m)) (hw : S.WeightedTwists C lift)
    (ht : InducedTwists.{u,v,w,t,r,s,a,z} S A dm lift) (hT : S.Represents T)
    (f : SchwartzBruhat G) (y : Λ) (b : Λ → ℂ) (j : ι) :
    b (p (O.ht j)) * O.compact.eval j (T (C.compactCut (HeightChart.point y) f)) =
      b y * O.compact.eval j (T (C.compactCut (HeightChart.point y) f)) := by
  let g := C.compactCut (HeightChart.point y) f
  obtain ⟨φ,hφ⟩ := O.compact.kernel.mkQ_surjective (T g)
  change O.compact.classOf φ = T g at hφ
  have hcut : O.compact.classOf (A.compactCut b φ) = b y • O.compact.classOf φ := by
    apply hs
    intro i μ
    obtain ⟨V, _, _, ρ, hρ, W, h⟩ := ht i μ
    have eig (ν : RealTorus Λ) :
        imaginaryTrace A.linear A.loc A.origin dm ρ hρ W ν φ =
          phase y ν * twistedDistribution dm ρ hρ W φ := by
      rw [← (h φ).2, ← (h φ).1, hφ, hT, hT]
      exact hw.eigen f y i μ ν
    rw [map_smul, smul_eq_mul, (h _).1, (h φ).1]
    exact ((heightCutoff σ hΛ A.linear A.loc A.origin dm ρ hρ W φ).2 y).mp eig b
  have he : A.compactCut b φ = D.compactCut (b ∘ p) φ := by
    apply Subtype.ext
    funext m
    simp only [HeightChart.compactCut_apply, ha, Function.comp_apply]
  rw [he] at hcut
  have hev := congrArg (O.compact.eval j) hcut
  rw [map_smul, smul_eq_mul] at hev
  change O.value j (D.compactCut (b ∘ p) φ) = b y * O.value j φ at hev
  rw [O.atHeight] at hev
  change b (p (O.ht j)) * O.compact.eval j (T g) = b y * O.compact.eval j (T g)
  rw [← hφ]
  exact hev

theorem compactPhiHeight : CompactPhiHeightStatement.{u,v,w,t,r,s,a,z} := by
  intro M _ _ _ _ _ _ _ _ B _ D ι O G _ _ _ _ _ _ I S hm hf hp E _ _ Λ σ _ _ hΛ
    C A p ha dm _ lift hw ht T hT
  have hlevel := (compactPhiConstruction S hm hf hp).2.1 T hT
  suffices hcut : O.RespectsHeight C p T from
    ⟨hcut, (OrbitalChart.orbitalExtension O).2.2 C p T hlevel hcut⟩
  intro f b j
  obtain ⟨F, _, he⟩ := heightMultiply_expansion C.linear C.loc C.origin f 0
  have hF (b : Λ → ℂ) :
      C.compactCut b f = ∑ y ∈ F, b y • C.compactCut (HeightChart.point y) f := by
    refine (he b).trans (Finset.sum_congr rfl fun y _ => ?_)
    have ep : (fun z : Λ => if z = y then (1 : ℂ) else 0) = HeightChart.point y := by
      funext z
      by_cases h : z = y <;> simp [HeightChart.point, h]
    rw [ep]
    rfl
  have h1 : f = ∑ y ∈ F, C.compactCut (HeightChart.point y) f := by
    have e : C.compactCut (fun _ => 1) f = f := by
      apply Subtype.ext
      funext g
      simp
    simpa only [e, one_smul] using hF (fun _ => 1)
  rw [hF b, map_sum, map_sum]
  conv_rhs => rw [h1, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  exact (slice_law σ hΛ hp.1 ha hw ht hT f y b j).symm

end Langlands.Stabilization.Local.CompactSpectrum
