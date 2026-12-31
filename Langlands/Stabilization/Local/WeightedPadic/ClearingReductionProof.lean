import Langlands.Stabilization.Local.WeightedPadic.HalfShiftClearing

/-! # Laurent continuation of the weighted sum from common clearing -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

namespace RationalChambers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ} {S : Set (RealTorus Λ)}

private theorem continuous_shift (C : RationalChambers L e R a) : Continuous C.shift := by
  apply QuotientAddGroup.continuous_mk.comp
  apply continuous_induced_rng.mpr
  exact continuous_pi fun x => continuous_id.clm_apply (continuous_const (y := C.realize x))

private theorem along (C : RationalChambers L e R a) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ho : IsOpen S) {u : RealTorus Λ → V} (hu : PoleFreeOn S u)
    (ξ : StrongDual ℝ a) : RayFraction S (fun s t => u (s + C.shift (t • ξ))) := by
  apply RayFraction.shift hu ho (δ := fun t => C.shift (t • ξ))
  · have ht : Continuous (fun t : ℝ => C.shift (t • ξ)) :=
      C.continuous_shift.comp (continuous_id.smul continuous_const)
    simpa only [zero_smul, show C.shift 0 = 0 from rfl] using ht.tendsto 0
  intro x
  simp only [shift, phase_mk, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have ha : AnalyticAt ℝ (fun t : ℝ => (t : ℂ) * (ξ (C.realize x) : ℂ) * Complex.I) 0 :=
    ((Complex.ofRealCLM.analyticAt 0).mul analyticAt_const).mul analyticAt_const
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp ha

private def adjusted (C : RationalChambers L e R a) {τ : TemperedOmega.{u} M} (D : C.Block τ)
    (T : D.H →L[ℂ] D.H) (r : Finset B → RealTorus Λ → ℂ) (P : Finset B)
    (s : RealTorus Λ) (l : StrongDual ℝ a) : D.H →L[ℂ] D.H :=
  ((r P s * r P (s + C.shift l))⁻¹ * r P (s + C.shift ((2 : ℝ)⁻¹ • l)) ^ 2) •
    (chamber a (D.J s) (D.opp s) P l * T)

private theorem shift_pair (h : C.HasStandardPairs τ N D S) {P : Finset B}
    (hP : P ∈ parabolics R a) (s : RealTorus Λ) (l : StrongDual ℝ a) :
    D.J s P l = D.J (s + C.shift l) P 0 ∧ product a (D.J s) (D.opp s) P l =
      product a (D.J (s + C.shift l)) (D.opp (s + C.shift l)) P 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he⟩ := h.2.2.2.2.2.1 ⟨P, hP⟩
  unfold product
  rw [(he s l).1, (he s l).2, (he _ 0).1, (he _ 0).2, show C.shift 0 = 0 from rfl, add_zero]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 650000 in
private theorem adjusted_ray (h : C.HasStandardPairs τ N D S)
    (hr : ∀ s ∈ S, RegularData R a (D.J s) (D.opp s)) (T : D.H →L[ℂ] D.H)
    (r : Finset B → RealTorus Λ → ℂ) {P : Finset B} (hP : P ∈ parabolics R a)
    {U : RealTorus Λ → D.H →L[ℂ] D.K P} {V : RealTorus Λ → D.K P →L[ℂ] D.H}
    {m : RealTorus Λ → ℂ} (hu : PoleFreeOn S U) (hv : PoleFreeOn S V) (hm : PoleFreeOn S m)
    (hn : ∀ s ∈ S, r P s ≠ 0)
    (hw : ∀ s ∈ S, ∀ t ∈ S,
      let W := (D.opp s P 0).comp ((D.J t P 0).comp T)
      W = (r P s * r P t) • (V s).comp (U t) ∧
      ∀ z ∈ S, m z • (product a (D.J z) (D.opp z) P 0 * W) = (r P z)^2 • W)
    (ξ : StrongDual ℝ a) :
    RayFraction S (fun s t => C.adjusted D T r P s (t • ξ)) := by
  have ho := h.2.2.1
  have hf := (C.along ho hm ((2 : ℝ)⁻¹ • ξ)).smul
    (RayFraction.pair (ContinuousLinearMap.compL ℂ D.H (D.K P) D.H)
      (RayFraction.fixed hv ho) (C.along ho hu ξ))
  obtain ⟨p,q,hp,hq,hq0,he⟩ := hf
  refine ⟨p,q,hp,hq,hq0,fun s hs => ?_⟩
  have hnear (v : StrongDual ℝ a) : ∀ᶠ t : ℝ in 𝓝 0, s + C.shift (t • v) ∈ S := by
    have ht : Continuous (fun t : ℝ => s + C.shift (t • v)) :=
      continuous_const.add (C.continuous_shift.comp (show Continuous (fun t : ℝ => t • v) from
        continuous_id.smul continuous_const))
    apply ht.continuousAt.eventually (ho.eventually_mem _)
    simpa only [zero_smul, show C.shift 0 = 0 from rfl, add_zero] using hs
  filter_upwards [he s hs, hnear ξ, hnear ((2 : ℝ)⁻¹ • ξ)] with t ht ht' ht''
  rw [ht]
  apply congrArg (q s t • ·)
  symm
  unfold adjusted chamber
  have htξ : (2 : ℝ)⁻¹ • (t • ξ) = t • ((2 : ℝ)⁻¹ • ξ) := smul_comm _ _ _
  simp only [htξ, (shift_pair h hP s (t • ((2 : ℝ)⁻¹ • ξ))).2,
    (shift_pair h hP s (t • ξ)).1, mul_assoc _ _ T]
  have hB := ((hr s hs).base P hP).2
  have hJ := ((hr s hs).base P hP).1
  have hw' := (hw s hs _ ht').1
  have hz := (hw s hs _ ht').2
  refine HalfShift.cancel (X := ((D.J s P 0).inverse.comp (D.J (s + C.shift (t • ξ)) P 0)) * T)
    hB ((hr _ ht'').base P hP).2 (pow_ne_zero 2 (hn s hs))
    (mul_ne_zero (hn s hs) (hn _ ht')) (pow_ne_zero 2 (hn _ ht'')) ?_ hw' (hz s hs) (hz _ ht'')
  ext x
  simp only [product, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    hJ.self_apply_inverse]

set_option maxHeartbeats 700000 in
private theorem adjusted_weight (T : D.H →L[ℂ] D.H) (r : Finset B → RealTorus Λ → ℂ)
    {s : RealTorus Λ} (hr : RegularData R a (D.J s) (D.opp s))
    (hn : ∀ P ∈ parabolics R a, r P s ≠ 0)
    {f : B → ℝ → ℂ} (hf : ∀ α ∈ R, f α 0 = 1 ∧ DifferentiableAt ℝ (f α) 0)
    (he : ∀ᶠ l in 𝓝 (0 : StrongDual ℝ a), ∀ P ∈ parabolics R a,
      r P (s + C.shift l) = r P s * HalfShift.factors a R P f l)
    (L' : StrongDual ℂ (D.H →L[ℂ] D.H)) :
    HasWeight R a (fun P l => L' (C.adjusted D T r P s l))
      (L' (weight R a (D.J s) (D.opp s) * T)) := by
  have hw := WeightedReal.regularWeight R a C.A.roots C.A.flat (D.J s) (D.opp s) hr
  let M := L'.comp ((ContinuousLinearMap.mul ℂ (D.H →L[ℂ] D.H)).flip T)
  have hc := HalfShift.corrected C.A.roots C.A.flat hw.2.1 hw.2.2.2.1 hf M
  apply hc.congr
  have ht : Tendsto (fun l : StrongDual ℝ a => (2 : ℝ)⁻¹ • l) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero, id_eq] using
      (tendsto_id (α := StrongDual ℝ a) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹
  filter_upwards [he, ht.eventually he] with l hl hl'
  intro P hP
  have hg := HalfShift.factors_half (fun α hα => (hf α hα).1) l (hn P hP) (hl P hP) (hl' P hP)
  simp only [adjusted, hg, map_smul, smul_eq_mul]
  rfl

set_option maxHeartbeats 800000 in
private theorem part_weight (h : C.HasStandardPairs τ N D S)
    (hr : ∀ s ∈ S, RegularData R a (D.J s) (D.opp s))
    {T : D.H →L[ℂ] D.H} (hc : C.ClearedPart τ D S T) :
    PoleFreeOn S (fun s => weight R a (D.J s) (D.opp s) * T) := by
  obtain ⟨r, hf, hp⟩ := hc
  obtain ⟨ξ, hξ⟩ := (dense_theta_domain C.A.roots C.A.flat).nonempty
  have hx : ∀ P ∈ parabolics R a, theta a P ξ ≠ 0 := hξ
  let F' := fun (P : Finset B) (s : RealTorus Λ) (t : ℝ) =>
    (theta a P ξ)⁻¹ • C.adjusted D T r P s (t • ξ)
  have hF : RayFraction S (fun s t => ∑ P ∈ parabolics R a, F' P s t) := by
    apply RayFraction.sum (p := F')
    intro P hP
    obtain ⟨U,V,m,hu,hv,hm,hn,hw⟩ := hp P hP
    exact (RayFraction.const (theta a P ξ)⁻¹).smul (adjusted_ray h hr T r hP hu hv hm hn hw ξ)
  apply hF.extract (Module.finrank ℝ (relativeSpace R a))
  intro s hs L'
  obtain ⟨f, hd, he⟩ := hf s hs
  have hn (P : Finset B) (hP : P ∈ parabolics R a) : r P s ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,hn,_⟩ := hp P hP
    exact hn s hs
  have hw := adjusted_weight T r (hr s hs) hn (f := f) hd he L'
  apply (hw.ray_tendsto C.A.roots C.A.flat hx).congr
  intro t
  simp only [raySum, F', map_sum, map_smul, smul_eq_mul, mul_comm]

end RationalChambers

/-- The pole-free Laurent presentation can in fact be chosen independently of
which point of the unitary torus is to be covered. -/
theorem clearingReduction : ClearingReductionStatement.{u,v,r} := by
  intro hclear F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hl N D S h hr t
  obtain ⟨n, T, hT, hc⟩ := hclear C τ hl N D S h
  have hw : PoleFreeOn S (fun s => weight R a (D.J s) (D.opp s)) := by
    have hi := PoleFreeOn.sum h.2.2.1 (I := Finset.univ)
      (p := fun i s => weight R a (D.J s) (D.opp s) * T i)
      (fun i _ => RationalChambers.part_weight h hr (hc i))
    simpa only [← Finset.mul_sum, hT, mul_one] using hi
  obtain ⟨p,q,hn,he⟩ := hw
  exact ⟨p,q,hn t,he⟩

end Langlands.Stabilization.Local.WeightedPadic
