import Langlands.Endoscopy.Tempered.TransverseSectionStatement
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Local sections by the strict inverse function theorem -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

universe f v g y b

namespace TransverseSection

variable {F : Type f} [NontriviallyNormedField F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A]
    {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [MulAction G Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B]

/-- Vary the conjugator and the affine coordinate at the same time. -/
private theorem differential [IsUltrametricDist F] [CharZero F] [CompleteSpace A]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →L[F] Y) (r : B →L[F] Y) (hi : Topology.IsEmbedding i)
    (he : 0 ∈ e.source) (hρ : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (ha : ∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹)
    (hd : ∀ m, i (d m) = i x * i m - i m * i x) :
    HasStrictFDerivAt (fun p : Y × B => (e p.1)⁻¹ • (x + r p.2)) (d.coprod r) 0 := by
  let j := i ∘L ContinuousLinearMap.fst F Y B
  let l := i ∘L r ∘L ContinuousLinearMap.snd F Y B
  have hE (a : Y × B →L[F] A) : HasStrictFDerivAt (fun p => exp (a p)) a 0 := by
    have h : HasStrictFDerivAt exp (1 : A →L[F] A) (a 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
    exact h.comp 0 a.hasStrictFDerivAt
  let H := fun p => exp (-j p) * (i x + l p) * exp (j p)
  have hH : HasStrictFDerivAt H (i ∘L (d.coprod r)) 0 := by
    refine (((hE (-j)).mul' (l.hasStrictFDerivAt.const_add (i x))).mul' (hE j)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp [j,l,hd,sub_eq_add_neg]
    abel
  have h' : (i ∘ fun p : Y × B => (e p.1)⁻¹ • (x + r p.2)) =ᶠ[𝓝 0] H := by
    have hball : ∀ᶠ p in 𝓝 (0 : Y × B), j p ∈ Metric.eball 0 (expSeries F A).radius := by
      apply (j.continuous.tendsto 0).eventually
      rw [map_zero]
      exact Metric.eball_mem_nhds _ (exponentialPositiveRadius F A)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he),
      hball] with p hp hb
    have hn : -j p ∈ Metric.eball 0 (expSeries F A).radius := by
      simpa [Metric.mem_eball] using hb
    have hinv : ρ (e p.1)⁻¹ = exp (-j p) := by
      have h₁ : exp (-j p) * ρ (e p.1) = 1 := by
        rw [hρ p.1 hp]
        change exp (-j p) * exp (j p) = 1
        rw [← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_left hn hb, neg_add_cancel, exp_zero]
      calc
        _ = exp (-j p) * ρ (e p.1) * ρ (e p.1)⁻¹ := by rw [h₁, one_mul]
        _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    change i ((e p.1)⁻¹ • (x + r p.2)) = _
    rw [ha, inv_inv, hinv, hρ p.1 hp, map_add]
    rfl
  refine HasStrictFDerivAt.of_comp_of_isEmbedding (f := i)
    (g := fun p : Y × B => (e p.1)⁻¹ • (x + r p.2)) ?_ i.hasStrictFDerivAt hi hH h'
  exact hi.isInducing.continuousAt_iff.mpr (hH.continuousAt.congr h'.symm)

private theorem onto (d : Y →L[F] Y) (q : Y →L[F] B) (r : B →L[F] Y)
    (hr : q.comp r = ContinuousLinearMap.id F B) (hker : q.ker ≤ d.range) :
    (d.coprod r).range = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : z - r (q z) ∈ q.ker := by
    change q (z - r (q z)) = 0
    rw [map_sub, ← ContinuousLinearMap.comp_apply, hr]
    exact sub_self _
  obtain ⟨m,hm⟩ := hker hz
  refine ⟨(m,q z), ?_⟩
  change d m + r (q z) = z
  change d m = z - r (q z) at hm
  rw [hm, sub_add_cancel]

end TransverseSection

theorem transverseSection : TransverseSectionStatement := by
  intro F _ _ _ _ A _ _ _ G _ _ _ Y _ _ _ _ B _ _ _ _ i ρ e x d χ q hi he he0 hρ ha hd hχ hq hs hker
  obtain ⟨r,hr⟩ := q.exists_rightInverse_of_surjective hs
  let a := fun b => x + r b
  have ha0 : a 0 = x := by simp [a]
  have ha' : HasStrictFDerivAt a r 0 := r.hasStrictFDerivAt.const_add x
  let l := ContinuousLinearEquiv.refl F B
  have hq' : HasStrictFDerivAt (χ ∘ a) (l : B →L[F] B) 0 := by
    have hd' : HasStrictFDerivAt χ q (a 0) := ha0.symm ▸ hq
    exact (hd'.comp 0 ha').congr_fderiv hr
  let w := hq'.localInverse (χ ∘ a) l 0
  have hw : ContinuousAt w (χ x) := by
    rw [← ha0]
    exact hq'.localInverse_continuousAt
  have hw0 : w (χ x) = 0 := by
    rw [← ha0]
    exact hq'.localInverse_apply_image
  have hleft : ∀ᶠ b in 𝓝 0, w (χ (a b)) = b := hq'.eventually_left_inverse
  refine ⟨a ∘ w, by simp only [Function.comp_apply,hw0,ha0], ?_, ?_, ?_⟩
  · exact (show Continuous a by unfold a; fun_prop).continuousAt.comp hw
  · rw [← ha0]
    exact hq'.eventually_right_inverse
  intro K hK
  let f := fun p : Y × B => (e p.1)⁻¹ • a p.2
  have hf : HasStrictFDerivAt f (d.coprod r) 0 :=
    TransverseSection.differential i ρ e x d r hi he hρ ha hd
  have hf0 : f 0 = x := by simp [f,he0,ha0]
  have hmap := hf.map_nhds_eq_of_surj (TransverseSection.onto d q r hr hker)
  rw [hf0] at hmap
  have ht : Tendsto (fun p : Y × B => (e p.1)⁻¹) (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt (fun p : Y × B => (e p.1)⁻¹) 0 :=
      ((show ContinuousAt e (0 : Y × B).1 from e.continuousAt he).comp
        (show ContinuousAt Prod.fst (0 : Y × B) from continuous_fst.continuousAt)).inv
    simpa [he0] using h.tendsto
  rw [← hmap, eventually_map]
  filter_upwards [ht hK, (continuous_snd.tendsto (0 : Y × B)).eventually hleft] with p hp hw'
  refine ⟨(e p.1)⁻¹,hp,?_⟩
  simp only [Function.comp_apply,f,hχ,hw']

end Langlands.Endoscopy.Tempered
