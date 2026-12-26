import Langlands.Stabilization.Local.WeightedReal.MeromorphicChambers
import Langlands.Stabilization.Local.WeightedReal.WeakRayProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrectionProof
import Langlands.Analysis.Meromorphic.FiniteDimensionalValues

/-! # Restriction of chamber operators along a common regular ray -/

noncomputable section

open Filter Set Metric Langlands.GMFamily Langlands.Analysis.Meromorphic
open Langlands.Analysis.SeveralComplex Langlands.TraceFormula.Ordinary.WeightedCharacter
open scoped Manifold Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s

namespace MeromorphicChambers

variable {n : ℕ} {Z : Type r} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A meromorphic function on `Z` pulls back along a holomorphic homeomorphism from `ℂⁿ`. -/
private theorem pullback {U : Set Z} {F : Z → V}
    (hf : IsMeromorphicOn 𝓘(ℂ, Z) F U) (q : (Fin n → ℂ) ≃ₜ Z)
    (hq : Differentiable ℂ q) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (F ∘ q) (q ⁻¹' U) := by
  have comp {W : Set Z} {f : Z → ℂ} (h : MDifferentiableOn 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) f W) :
      MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (f ∘ q) (q ⁻¹' W) :=
    mdifferentiableOn_iff_differentiableOn.mpr
      ((mdifferentiableOn_iff_differentiableOn.mp h).comp hq.differentiableOn (mapsTo_preimage _ _))
  refine ⟨hf.1.preimage q.continuous, hf.2.1.preimage q.isOpenMap,
    fun μ => comp (hf.2.2.1 μ), fun z => ?_⟩
  obtain ⟨W, ho, hc, hz, g, h, hg, ⟨x, hx, hne⟩, hh, he⟩ := hf.2.2.2 (q z)
  refine ⟨q ⁻¹' W, ho.preimage q.continuous, ?_, hz, g ∘ q, h ∘ q, comp hg,
    ⟨q.symm x, by simpa using hx, by simpa using hne⟩, fun μ => comp (hh μ), fun w hw => he _ hw⟩
  change IsConnected (q.toEquiv ⁻¹' W)
  rw [← q.toEquiv.image_symm_eq_preimage]
  exact hc.image _ q.symm.continuous.continuousOn

/-- Near the origin, the product of the defining functions of the finitely many exceptional
sets meeting a neighbourhood of `q 0` is a local divisor for the pulled back domain. -/
private theorem divisor {D : Set (Set Z)} (hD : LocallyFiniteDivisors D)
    (hd : Dense (⋃₀ D)ᶜ) (q : (Fin n → ℂ) ≃ₜ Z) (hq : Differentiable ℂ q) :
    HasLocalDivisor (q ⁻¹' (⋃₀ D)ᶜ) := by
  classical
  choose f hf he using fun d : D => hD.2 d d.property
  obtain ⟨W, hW, hfW⟩ := hD.1 (q 0)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (q.continuous.continuousAt.preimage_mem_nhds hW)
  let T := hfW.toFinset
  let b := fun z => ∏ d ∈ T, f d (q z)
  refine ⟨ball 0 r, b, isOpen_ball, (convex_ball _ _).isPreconnected, mem_ball_self hr, ?_, ?_, ?_⟩
  · have hprod (s : Finset D) : Differentiable ℂ (fun z => ∏ d ∈ s, f d (q z)) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using
          (differentiable_const (𝕜 := ℂ) (E := Fin n → ℂ) (1 : ℂ))
      | @insert d s hds ih =>
        simp only [Finset.prod_insert hds]
        exact ((hf d).comp hq).mul ih
    exact (hprod T).differentiableOn
  · obtain ⟨z, hz, hz'⟩ := (hd.preimage q.isOpenMap).inter_nhds_nonempty (ball_mem_nhds 0 hr)
    refine ⟨z, hz', Finset.prod_ne_zero_iff.mpr fun d _ hn => hz ?_⟩
    exact mem_sUnion.mpr ⟨d, d.property, by rw [he d]; exact hn⟩
  · intro z hz hb hbad
    obtain ⟨d, hd', hzd⟩ := mem_sUnion.mp hbad
    let d' : D := ⟨d, hd'⟩
    have ht : d' ∈ T := hfW.mem_toFinset.mpr ⟨q z, hzd, hrW hz⟩
    have hmem : q z ∈ (d' : Set Z) := hzd
    rw [he d'] at hmem
    exact Finset.prod_ne_zero_iff.mp hb d' ht hmem

end MeromorphicChambers

open MeromorphicChambers in
/-- Choose one regular direction for all chambers and restrict the prescribed actions. -/
theorem meromorphicChambers : MeromorphicChambersStatement.{u,v,w,z,r,s} := by
  intro E _ _ _ R a hR ha V _ _ _ I H _ _ ℓ B x Z _ _ n e C ν Y _ _ _ F L p D h hproj
  classical
  let q := C.toHomeomorph.trans (Homeomorph.addLeft ν)
  have hq : Differentiable ℂ q := (differentiable_const ν).add C.differentiable
  let T := parabolics R a
  have hres (S : T) := (weakRay (V := V)).2 n ((fun w => L S (F S w)) ∘ q)
    (q ⁻¹' (⋃₀ D S)ᶜ)
    (pullback ((h S S.property).2.1.continuousLinearMap_comp (L S)) q hq)
    (divisor (h S S.property).1 (h S S.property).2.1.2.1 q hq)
  choose A ho hd he using hres
  let G := ⋂ S, A S
  have hG : Dense G := dense_iInter_of_isOpen ho hd
  have hGo : IsOpen G := isOpen_iInter_of_finite ho
  have hreg : Dense (BanachWeight.regular R a) := dense_theta_domain hR ha
  obtain ⟨ξ, hξ, hξ'⟩ := (hreg.inter_of_isOpen_right
    (hG.preimage e.toHomeomorph.isOpenMap) (hGo.preimage e.continuous)).nonempty
  have hA (S : T) : e ξ ∈ A S := mem_iInter.mp (show e ξ ∈ G from hξ') S
  let c := fun (S : Finset E) (t : ℝ) => p S (t • ξ) • L S (F S (q (realSlice 0 (t • e ξ))))
  refine ⟨ξ, hξ, c, ?_, ?_⟩
  · intro S hS
    have hs : AnalyticAt ℝ (fun t : ℝ => t • ξ) 0 :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ℝ) (F := StrongDual ℝ a)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ξ) (0 : ℝ)
    have hp : AnalyticAt ℝ (p S) ((0 : ℝ) • ξ) := by simpa using (h S hS).2.2
    exact (hp.comp (f := fun t : ℝ => t • ξ) hs).meromorphicAt.smul
      (he ⟨S,hS⟩ (e ξ) (hA ⟨S,hS⟩)).2
  · intro i
    rw [eventually_all_finset]
    intro S hS
    have ht : Tendsto (fun t : ℝ => t • ξ) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t • ξ) := by fun_prop
      have hc' : Tendsto (fun t : ℝ => t • ξ) (𝓝[≠] 0) (𝓝 ((0 : ℝ) • ξ)) :=
        hc.continuousAt.continuousWithinAt
      rwa [zero_smul] at hc'
    filter_upwards [ht.eventually (hproj i S hS), (he ⟨S,hS⟩ (e ξ) (hA ⟨S,hS⟩)).1] with t hb ht'
    dsimp only at hb
    rw [map_smul] at hb
    exact hb ht'

end Langlands.Stabilization.Local.WeightedReal
