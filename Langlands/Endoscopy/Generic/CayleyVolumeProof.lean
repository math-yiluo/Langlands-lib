import Langlands.Endoscopy.Generic.CayleyVolume
import Langlands.Endoscopy.Generic.ChartVolumeProof
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Local Haar volumes via the analytic Cayley group law -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Generic
universe g

variable {F : Type} [NontriviallyNormedField F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace F V]
  {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem axes (f : V × V → V) (hf : AnalyticAt F f 0)
    (hl : ∀ᶠ x in 𝓝 (0 : V), f (x, 0) = 0) (hr : ∀ᶠ x in 𝓝 (0 : V), f (0, x) = 0) :
    HasStrictFDerivAt f (0 : V × V →L[F] V) 0 := by
  have hd := hf.hasStrictFDerivAt
  let D := fderiv F f 0
  have hz (s : V →L[F] V × V) (h : ∀ᶠ x in 𝓝 (0 : V), f (s x) = 0) (x : V) : D (s x) = 0 := by
    have hd' : HasFDerivAt f D (s 0) := by rw [map_zero]; exact hd.hasFDerivAt
    have hc : HasFDerivAt (f ∘ s) (0 : V →L[F] V) 0 :=
      (hasFDerivAt_const (0 : V) (0 : V)).congr_of_eventuallyEq h
    have he := (hd'.comp 0 s.hasFDerivAt).unique hc
    exact DFunLike.congr_fun he x
  have he : D = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    change D (x, y) = 0
    have hx : D (x, 0) = 0 := hz (ContinuousLinearMap.inl F V V) hl x
    have hy : D (0, y) = 0 := hz (ContinuousLinearMap.inr F V V) hr y
    simpa [hx, hy] using (map_add D (x, 0) (0, y))
  rw [← he]
  exact hd

private theorem inv_analytic {f : V → A} (h : AnalyticAt F f 0) (hu : IsUnit (f 0)) :
    AnalyticAt F (fun x => Ring.inverse (f x)) 0 :=
  (analyticAt_inverse (𝕜 := F) hu.unit).comp (f := f) (x := 0) h

private theorem units_near {f : V → A} (h : ContinuousAt f 0) (hu : IsUnit (f 0)) :
    ∀ᶠ x in 𝓝 (0 : V), IsUnit (f x) :=
  h.preimage_mem_nhds (Units.isOpen.mem_nhds hu)

/-- The Cayley relation gives an analytic local product with linear term addition. -/
theorem cayleyAddition [CharZero F]
    (ρ : G →* A) (i : V →L[F] A) (p : A →L[F] V) (e : OpenPartialHomeomorph V G)
    (hp : Function.LeftInverse p i) (h0 : 0 ∈ e.source) (he : e 0 = 1)
    (hc : ∀ᶠ y in 𝓝 (0 : V), ρ (e y) * (1 - i y) = 1 + i y) :
    HasStrictFDerivAt (fun z : V × V => e.symm (e z.1 * e z.2) - (z.1 + z.2))
      (0 : V × V →L[F] V) 0 := by
  have h1 : AnalyticAt F (fun _ : V => (1 : A)) 0 := analyticAt_const
  have hm : AnalyticAt F (fun y => 1 - i y) 0 := h1.sub (i.analyticAt _)
  have hu : IsUnit (1 - i 0) := by simp
  have ha : AnalyticAt F (fun y => ρ (e y)) 0 := by
    apply ((h1.add (i.analyticAt _)).mul (inv_analytic hm hu)).congr
    filter_upwards [hc, units_near hm.continuousAt hu] with y hy hyu
    change (1 + i y) * Ring.inverse (1 - i y) = ρ (e y)
    rw [← hy, Ring.mul_inverse_cancel_right _ _ hyu]
  let M := fun z : V × V => ρ (e z.1 * e z.2)
  have hM : AnalyticAt F M 0 := by
    simp only [M, map_mul]
    exact (ha.comp (x := (0 : V × V)) (f := Prod.fst) analyticAt_fst).mul
      (ha.comp (x := (0 : V × V)) (f := Prod.snd) analyticAt_snd)
  have h2 : IsUnit (M 0 + 1) := by
    have ht := (show IsUnit (1 + 1 : F) from isUnit_iff_ne_zero.mpr (by norm_num)).map
      (algebraMap F A)
    simpa [M, he] using ht
  have hP : AnalyticAt F (fun z => M z + 1) 0 := hM.add analyticAt_const
  have hL : AnalyticAt F (fun z : V × V => e.symm (e z.1 * e z.2)) 0 := by
    have hce := e.continuousAt h0
    have ht : (1 : G) ∈ e.target := he ▸ e.map_source h0
    have htend : Tendsto (fun z : V × V => e z.1 * e z.2) (𝓝 0) (𝓝 1) := by
      have hl : ContinuousAt (fun z : V × V => e z.1) 0 :=
        hce.comp (f := Prod.fst) (x := (0 : V × V)) continuous_fst.continuousAt
      have hr : ContinuousAt (fun z : V × V => e z.2) 0 :=
        hce.comp (f := Prod.snd) (x := (0 : V × V)) continuous_snd.continuousAt
      simpa [he] using! (hl.mul hr).tendsto
    have hs : Tendsto e.symm (𝓝 1) (𝓝 0) := by
      simpa [← he, e.left_inv h0] using (e.symm.continuousAt ht).tendsto
    apply ((p.analyticAt _).comp ((inv_analytic hP h2).mul (hM.sub analyticAt_const))).congr
    filter_upwards [(hs.comp htend).eventually hc, htend.eventually (e.open_target.eventually_mem ht),
      units_near hP.continuousAt h2] with z hz hzt hzu
    let y := e.symm (e z.1 * e z.2)
    change ρ (e (e.symm (e z.1 * e z.2))) * (1 - i y) = 1 + i y at hz
    rw [e.right_inv hzt] at hz
    change M z * (1 - i y) = 1 + i y at hz
    have hzy : M z - 1 = (M z + 1) * i y := by
      rw [mul_sub, mul_one, sub_eq_iff_eq_add] at hz
      rw [add_mul, one_mul, sub_eq_iff_eq_add]
      refine hz.trans ?_
      abel
    change p (Ring.inverse (M z + 1) * (M z - 1)) = y
    rw [hzy, Ring.inverse_mul_cancel_left _ _ hzu, hp y]
  apply axes _ (hL.sub (analyticAt_fst.add analyticAt_snd))
  · filter_upwards [e.open_source.eventually_mem h0] with y hy
    simp [he, e.left_inv hy]
  · filter_upwards [e.open_source.eventually_mem h0] with y hy
    simp [he, e.left_inv hy]

/-- Compare Haar measures using the derivative of the local group law. -/
theorem cayleyVolume : CayleyVolumeStatement := by
  intro F _ _ V _ _ _ _ A _ _ _ G _ _ _ _ _ ρ i p e hp h0 he hc
  exact chartVolume (F := F) e h0 he (cayleyAddition ρ i p e hp h0 he hc)

end Langlands.Endoscopy.Generic
