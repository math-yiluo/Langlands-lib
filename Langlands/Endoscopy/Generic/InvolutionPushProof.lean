import Langlands.Endoscopy.Generic.InvolutionPush
import Langlands.Endoscopy.Generic.InvolutionExponentialProof
import Langlands.Endoscopy.Generic.InvolutionDescentProof
import Langlands.Endoscopy.Generic.SpectralNeighborhoodProof
import Langlands.Endoscopy.Tempered.ExponentialHaarProof
import Langlands.HarmonicAnalysis.Distribution.RenardHaarDensityProof
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Haar and fiber normalization for a split anti-involution -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace HarmonicAnalysis MeasureTheory Filter Tempered _root_.Topology
open scoped NNReal Pointwise
universe g h
namespace InvolutionPush

private theorem split {F : Type} [NontriviallyNormedField F] [CharZero F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M]
    [NormedAddCommGroup T] [NormedSpace F T]
    {A : Type} [NormedRing A] [NormedAlgebra F A]
    (i : (M × T) ≃L[F] A) (σ : A →L[F] A) (hσ : ∀ y, σ (i y) = -i (-y.1,y.2)) :
    Function.Involutive σ ∧
    Module.finrank F (LinearMap.ker (σ.toLinearMap - LinearMap.id)) = Module.finrank F M := by
  constructor
  · intro a
    obtain ⟨y,rfl⟩ := i.surjective a
    rw [hσ, map_neg, hσ]
    simp
  let j := i.toLinearEquiv.toLinearMap.comp (LinearMap.inl F M T)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.fst (i.injective h)
  suffices LinearMap.ker (σ.toLinearMap - LinearMap.id) = LinearMap.range j by
    rw [this, LinearMap.finrank_range_of_inj hj]
  ext a
  obtain ⟨⟨m,t⟩,rfl⟩ := i.surjective a
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  change σ (i (m,t)) = i (m,t) ↔ _
  rw [hσ, ← map_neg, i.injective.eq_iff]
  constructor
  · intro h
    have := HasUniqueDiv.of_isTorsionFree F T
    have ht : t = 0 := neg_eq_self.mp (congrArg Prod.snd h)
    exact ⟨m, by rw [ht]; rfl⟩
  · rintro ⟨v,hv⟩
    have ht : (0 : T) = t := congrArg Prod.snd (i.injective hv)
    simp [← ht]

private theorem test {G : Type g} [Group G] [TopologicalSpace G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] : ∃ u : SchwartzBruhat G, Distribution.ofMeasure μ u = 1 := by
  obtain ⟨U,hc,ho,h1,_⟩ := HarmonicAnalysis.exists_compact_clopen
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  let u := Hecke.TestFunction.characteristic ho hc
  have hu : Distribution.ofMeasure μ u ≠ 0 :=
    Distribution.RenardHaar.ofMeasure_characteristic_ne_zero μ ho hc ⟨1,h1⟩
  exact ⟨(Distribution.ofMeasure μ u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩

private theorem small {F : Type} [NontriviallyNormedField F] {T : Type}
    [NormedAddCommGroup T] [NormedSpace F T] (Z : AddSubgroup T)
    (ho : IsOpen (Z : Set T)) (hc : IsCompact (Z : Set T))
    {W : Set T} (hW : W ∈ 𝓝 (0 : T)) {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, let S := (scaledSubgroup Z (t n) : Set T)
                   S ⊆ W ∧ IsOpen S ∧ IsCompact S := by
  filter_upwards [ht.eventually (eventually_singleton_add_smul_subset hc.isBounded hW)] with n hn
  have hset : (scaledSubgroup Z (t n) : Set T) = t n • (Z : Set T) := by
    ext y
    exact Set.mem_smul_set_iff_inv_smul_mem.symm
  dsimp only
  rw [hset]
  refine ⟨?_, ho.smul _, hc.smul _⟩
  change (t n : F) • (Z : Set T) ⊆ W
  simpa only [Set.singleton_add, zero_add, Set.image_id'] using hn

end InvolutionPush

open scoped _root_.Matrix.Norms.Operator
set_option maxHeartbeats 1200000 in
theorem involutionPush : InvolutionPushStatement.{g,h} := by
  intro F _ _ _ _ _ _ M T _ _ _ _ _ _ _ _ A _ _ _ G _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _
    θ ι ρ i σ δ hr hi hfix h1 hm ht hσ
  have := FiniteDimensional.complete F M
  have := FiniteDimensional.complete F T
  have := FiniteDimensional.complete F A
  obtain ⟨hinv,hdim⟩ := InvolutionPush.split i σ hσ
  refine ⟨?_, ?_, ?_⟩
  · rw [hr.toIsEmbedding.continuous_iff]
    have h : ρ ∘ θ = σ ∘ ρ ∘ Inv.inv := by ext g; simp [ht]
    rw [h]
    exact σ.continuous.comp (hr.continuous.comp continuous_inv)
  · intro g
    apply hr.injective
    simpa only [ht, map_inv, inv_inv] using hinv (ρ g)
  let K := AlgebraicClosure F
  let _ : NormedField K := spectralNorm.normedField F K
  let _ : NormedAlgebra F K := spectralNorm.normedAlgebra F K
  let _ : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra F
  let l := Algebra.leftMulMatrix (Module.finBasis F A)
  let r := l.toMonoidHom.comp (ρ.comp ι)
  have hc : Continuous r := l.toLinearMap.continuous_of_finiteDimensional.comp
    (hr.continuous.comp hi.continuous)
  have h2 : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr two_ne_zero
  obtain ⟨V,hV,hconj,hV1,_,hs⟩ := spectralNeighborhood.{h,0,0,0} r hc _ h2
  obtain ⟨e,he,he1,heρ,had,hf⟩ := involutionExponential θ ι ρ i σ hr hi hfix h1 hm ht hσ
  obtain ⟨f,hf0,hf1,hfv,hfe⟩ := hf V hV.isOpen hV1
  refine ⟨V,e,f,hV,hV1,fun j m => by simpa only [inv_inv] using hconj j⁻¹ m,
    he,he1,heρ,had,hf0,hf1,hfv,hfe,?_⟩
  intro μ _ _ ν _ _ dT _ Z ho hZ
  let j := i.toContinuousLinearMap.comp (ContinuousLinearMap.inr F M T)
  have hj : IsEmbedding j := by
    have hl : Function.LeftInverse (fun a => (i.symm a).2) j := by
      intro v
      change (i.symm (i (0,v))).2 = v
      rw [i.symm_apply_apply]
    exact hl.isEmbedding i.symm.continuous.snd j.continuous
  have hrep (v) (hv : v ∈ f.source) : (ρ.comp ι) (f v) = exp (j v) := by
    rw [MonoidHom.comp_apply, (hfe v hv).2]
    exact (heρ _ (hfe v hv).1).1
  obtain ⟨c,hc,W,hw,_,hsmall⟩ := exponentialHaar ν dT j (ρ.comp ι) f Z hj hf0 hf1 hrep ho hZ
  have hν : (c • ν).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul ν hc.ne'
  obtain ⟨P,hP,hfib⟩ := involutionDescent μ (c • ν) θ ι V K ρ σ.toLinearMap hr hi hfix
    h1 hm hinv ht hV hconj (hs K)
  obtain ⟨u,hu⟩ := InvolutionPush.test μ
  rw [hdim] at hfib
  refine ⟨c,P,u,hc,hν,inferInstance,hP,hfib,hu,?_⟩
  intro t ht
  filter_upwards [InvolutionPush.small Z ho hZ hw ht] with n hn
  exact (hsmall _ hn.1 hn.2.1 hn.2.2).1

end Langlands.Endoscopy.Generic
