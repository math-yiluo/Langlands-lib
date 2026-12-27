import Langlands.Stabilization.Ordinary.Spectral.UnitaryInterpolation
import Langlands.TraceFormula.Ordinary.CompactCentralLift

/-! Compressed compactly supported integrated actions interpolate finite operator data. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

open MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit

universe u v
variable {G : Type u} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg]

theorem mem_of_integrals [LocallyCompactSpace G] [T2Space G] [dg.IsOpenPosMeasure]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    (V : Submodule ℂ Y) {F : G → Y} (hc : Continuous F)
    (h : ∀ f : C_c(G, ℂ), (∫ g, f g • F g ∂dg) ∈ V) (x : G) : F x ∈ V := by
  by_contra hx
  obtain ⟨d,hd,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let L := LinearMap.toContinuousLinearMap d
  let p (g : G) := L (F g)
  have hp : Continuous p := L.continuous.comp hc
  obtain ⟨b,hb,hs,_,hb'⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := x)) isOpen_univ (Set.subset_univ _)
  have hs' : HasCompactSupport b := hs
  let f : C_c(G, ℂ) := ⟨⟨fun g => b g • conj (p g),
    b.continuous.smul hp.star⟩, hs'.smul_right⟩
  let k (g : G) := b g * ‖p g‖ ^ 2
  have hk : Continuous k := b.continuous.mul (hp.norm.pow 2)
  have hpos : 0 < ∫ g, k g ∂dg := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := x) hk
      (hk.integrable_of_hasCompactSupport hs'.mul_right)
      (fun g => mul_nonneg (hb' g).1 (sq_nonneg _))
    have hx' : p x ≠ 0 := hd
    have hbx : b x = 1 := hb (Set.mem_singleton x)
    simp [k,hbx,hx']
  have hv : L (∫ g, f g • F g ∂dg) = 0 := by
    apply (Submodule.mem_bot ℂ).mp
    rw [← hz]
    exact ⟨_, h f, rfl⟩
  have hi : Integrable (fun g => f g • F g) dg :=
    (f.continuous.smul hc).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  have : (↑(∫ g, k g ∂dg) : ℂ) = 0 := by
    rw [← integral_complex_ofReal, ← hv, ← L.integral_comp_comm hi]
    apply integral_congr_ae
    refine ae_of_all _ fun g => ?_
    change (k g : ℂ) = L (f g • F g)
    rw [map_smul, smul_eq_mul]
    change (↑(b g * ‖p g‖ ^ 2) : ℂ) = ((b g : ℂ) * conj (p g)) * p g
    rw [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  exact hpos.ne' (Complex.ofReal_eq_zero.mp this)

variable [Group G] [SecondCountableTopology G] {X : Type*}
    (r : X → UnitaryClass.{u,v} G)
    (V : ∀ a, Submodule ℂ (Space r a)) [∀ a, FiniteDimensional ℂ (V a)]

/-- Integrated action compressed on both sides to the specified finite subspace. -/
def compact (a : X) : C_c(G, ℂ) →ₗ[ℂ] Module.End ℂ (V a) where
  toFun f := (V a).orthogonalProjectionOnto.toLinearMap.comp
    (((r a).integratedLinear dg f).toLinearMap.comp (V a).subtype)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    simp
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    simp

private theorem compact_integral (a : X) (x : V a) (f : C_c(G, ℂ)) :
    compact dg r V a f x = ∫ g, f g • (V a).orthogonalProjectionOnto
      (action (r a).model g x.val) ∂dg := by
  change (V a).orthogonalProjectionOnto ((r a).model.integrated dg f x.val) = _
  have hc : Continuous (fun g => (r a).model.act g x.val) :=
    continuous_induced_rng.mpr ((r a).model.continuous x.val.val)
  have hi : Integrable (fun g => f g • (r a).model.act g x.val) dg :=
    (f.continuous.smul hc).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  rw [UnitaryModel.integrated_apply, ← (V a).orthogonalProjectionOnto.integral_comp_comm hi]
  exact integral_congr_ae (ae_of_all _ fun g => map_smul (V a).orthogonalProjectionOnto
    (f g) ((r a).model.act g x.val))

variable [LocallyCompactSpace G] [T2Space G] [dg.IsOpenPosMeasure]

theorem compact_translates (s : Finset X) : Translates r V (compact dg r V) s := by
  let ι := Σ a : ↥s, Fin (Module.finrank ℂ (V a.val))
  let l (i : ι) := i.1.val
  let b (a : X) := Module.finBasis ℂ (V a)
  let v (i : ι) : V (l i) := b (l i) i.2
  let F (g : G) (i : ι) := (V (l i)).orthogonalProjectionOnto
    (action (r (l i)).model g (v i).val)
  have hc : Continuous F := continuous_pi fun i =>
    (V (l i)).orthogonalProjectionOnto.continuous.comp
      (show Continuous (fun g => action (r (l i)).model g (v i).val) from
        continuous_induced_rng.mpr ((r (l i)).model.continuous (v i).val.val))
  let test : C_c(G, ℂ) →ₗ[ℂ] (∀ i : ι, V (l i)) := LinearMap.pi fun i =>
    (LinearMap.applyₗ (v i)).comp (compact dg r V (l i))
  have ht (f : C_c(G, ℂ)) : (∫ g, f g • F g ∂dg) ∈ LinearMap.range test := by
    refine ⟨f, funext fun i => ?_⟩
    have hi : Integrable (fun g => f g • F g) dg :=
      (f.continuous.smul hc).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
    exact (compact_integral dg r V (l i) (v i) f).trans
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun j => ↥(V (l j))) i).integral_comp_comm hi)
  intro g
  obtain ⟨f,hf⟩ := mem_of_integrals dg (LinearMap.range test) hc ht g
  refine ⟨f, fun a ha => ?_⟩
  let B := (V a).orthogonalProjectionOnto.toLinearMap.comp
    ((action (r a).model g).toLinearMap.comp (V a).subtype)
  have he : compact dg r V a f = B := (b a).ext fun j => congrFun hf ⟨⟨a,ha⟩,j⟩
  exact fun x => DFunLike.congr_fun he x

theorem compact_interpolate (hr : Function.Injective r) (s : Finset X)
    (A : ∀ a, Module.End ℂ (V a)) : ∃ f : C_c(G, ℂ), ∀ a ∈ s, compact dg r V a f = A a :=
  (compact_translates dg r V s).interpolate hr A

end Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit
