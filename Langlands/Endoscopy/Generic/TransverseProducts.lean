import Langlands.Endoscopy.Generic.TransverseAction
import Langlands.Endoscopy.Generic.TransverseBox
import Langlands.Endoscopy.Generic.TransverseFixed

/-! # Twisted products of rational exponentials -/

noncomputable section
open _root_.CategoryTheory _root_.AlgebraicGeometry Filter
open scoped _root_.CategoryTheory.MonObj _root_.Topology
namespace Langlands.Endoscopy.Generic.Transverse
open GroupScheme Weighted Weighted.RationalLie LieKernel LieKernel.CartanExponentialProof
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "L" => Space G

/-- Use the moving inverse to change from ordinary to reference coordinates.
The twisted inverse factor then has linear argument `x - A x`. -/
theorem products (b : G ≅ G) (s : rationalPoints G) :
    letI := LocalGalois.localNormedField F
    ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace F X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace F Y] [CompleteSpace Y] [IsModuleTopology F (X × Y)]
      (i j : (X × Y) ≃ₗ[F] L) (A : X →L[F] X),
      (∀ x, j (A x,0) = i (x,0)) →
      (∀ x, j (A x - x,0) = lieKernelLieEquivOfIso b F (i (x,0))) →
      (∀ y, j (0,y) = i (0,y)) →
      ∃ d e q r : OpenPartialHomeomorph (X × Y) (rationalPoints G),
        ChartAddition F d ∧ (∀ z ∈ d.source, IsLieExponential G (i z) (d z)) ∧
        (∀ z ∈ e.source, IsLieExponential G (j z) (e z)) ∧
        ChartAddition F q ∧ ChartAddition F r ∧ MixedTranslation F q e ∧
        ∀ᶠ z : X × Y in 𝓝 0,
          q z = d (z.1,0) * d (0,z.2) * (rationalPoints.map b.hom (d (z.1,0)))⁻¹ ∧
          r z = MulAut.conj s (d (z.1,0) * d (0,z.2)) := by
  let := LocalGalois.localNormedField F
  intro X Y _ _ _ _ _ _ _ i j A hA hT hY
  obtain ⟨e,he,he',hinv⟩ := exponential G j
  obtain ⟨d,hd,hd',-⟩ := exponential G i
  have ht {V : Type} [NormedAddCommGroup V] (f : V → X × Y) (hf : Continuous f) (hz : f 0 = 0) :
      Tendsto f (𝓝 0) (𝓝 0) := hf.tendsto' _ _ hz
  have hs := e.open_source.mem_nhds he.1
  have hs' := d.open_source.mem_nhds hd.1
  have hx : ∀ᶠ x in 𝓝 0, d (x,0) = e (A x,0) ∧
      (rationalPoints.map b.hom (d (x,0)))⁻¹ = e (x - A x,0) := by
    filter_upwards [ht (fun x => (x,0)) (continuous_id.prodMk continuous_const) rfl hs',
      ht (fun x => (A x,0)) (A.continuous.prodMk continuous_const) (by simp) hs,
      ht (fun x => (A x - x,0)) ((A.continuous.sub continuous_id).prodMk continuous_const)
        (by simp) hs,
      ht (fun x => -(A x - x,(0 : Y)))
        ((A.continuous.sub continuous_id).prodMk continuous_const).neg (by simp) hs] with x hx ha hu hn
    have hd0 := hd' (x,0) hx
    have he0 := he' (A x,0) ha
    rw [hA] at he0
    have h := hd0.map b.hom
    have h' := he' (A x - x,0) hu
    rw [hT] at h'
    have heq := lieExponential_unique h h'
    refine ⟨lieExponential_unique hd0 he0,?_⟩
    rw [heq,hinv _ hu hn,Prod.neg_mk,neg_zero,neg_sub]
  have hy : ∀ᶠ y in 𝓝 0, d (0,y) = e (0,y) := by
    have H := ht (fun y => (0,y)) (continuous_const.prodMk continuous_id) rfl
    filter_upwards [H hs,H hs'] with y hy hy'
    have h := he' (0,y) hy
    rw [hY] at h
    exact lieExponential_unique (hd' _ hy') h
  obtain ⟨q,r,hqr⟩ := coordinates he hd s (rationalPoints.map b.hom) A hx hy
  exact ⟨d,e,q,r,hd,hd',he',hqr⟩

omit [CharZero F] in
theorem compatible :
    letI := LocalGalois.localNormedField F
    ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace F X] [NormedAddCommGroup Y] [NormedSpace F Y]
    (i : (X × Y) ≃ₗ[F] L) {d : OpenPartialHomeomorph (X × Y) (rationalPoints G)}
    (b : G ≅ G) (_hd : ∀ z ∈ d.source, IsLieExponential G (i z) (d z))
    (k : rationalPoints G) (_hk : rationalPoints.map b.hom k = k)
    (a : X ≃ₗ[F] X) (g : Y ≃ₗ[F] Y)
    (_ha : ∀ x, i (a x,0) = conjugation G k (i (x,0)))
    (_hg : ∀ y, i (0,g y) = conjugation G k (i (0,y))),
    Compatible (rationalPoints.map b.hom) d k a g := by
  let := LocalGalois.localNormedField F
  intro X Y _ _ _ _ i d b hd k hk a g ha hg
  refine ⟨hk,?_,?_⟩
  · intro x hx hx'
    have h := hd (a x,0) hx'
    rw [ha] at h
    exact lieExponential_unique h (conjugateExp G k (hd _ hx))
  · intro y hy hy'
    have h := hd (0,g y) hy'
    rw [hg] at h
    exact lieExponential_unique h (conjugateExp G k (hd _ hy))

omit [CharZero F] in
theorem smallAxes (b : G ≅ G) :
    letI := LocalGalois.localNormedField F
    ∀ {U V : Type} [NormedAddCommGroup U] [NormedSpace F U] [FiniteDimensional F U]
      [IsUltrametricDist U] [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
      [IsUltrametricDist V] (l : (U × V) ≃ₗ[F] L)
      (c : OpenPartialHomeomorph (U × V) (rationalPoints G)),
      ChartAddition F c → (∀ z ∈ c.source, IsLieExponential G (l z) (c z)) →
      (∀ y, lieKernelLieEquivOfIso b F (l (0,y)) = l (0,y)) →
      ∀ᶠ v in 𝓝 (0 : V), let k := c (0,v)
        IsLieExponential G (l (0,v)) k ∧ rationalPoints.map b.hom k = k ∧
        (∀ x x', l (x',0) = conjugation G k (l (x,0)) → ‖x'‖ ≤ ‖x‖) ∧
        (∀ y y', l (0,y') = conjugation G k (l (0,y)) → ‖y'‖ ≤ ‖y‖) := by
  let := LocalGalois.localNormedField F
  intro U V _ _ _ _ _ _ _ _ l c hc he hf
  have h0 : Tendsto (fun v : V => ((0 : U),v)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  have ht : Tendsto c (𝓝 0) (𝓝 1) := by simpa only [hc.2.1] using (c.continuousAt hc.1).tendsto
  filter_upwards [h0 (c.open_source.mem_nhds hc.1),(ht.comp h0).eventually (small l)] with v hv hk
  have h := he (0,v) hv
  have h' := h.map b.hom
  change IsLieExponential G (lieKernelLieEquivOfIso b F (l (0,v))) _ at h'
  rw [hf] at h'
  change ∀ z, ‖l.symm (conjugation G (c (0,v)) (l z))‖ ≤ ‖z‖ at hk
  refine ⟨h,lieExponential_unique h' h,?_,?_⟩
  · intro x x' hx
    simpa only [← hx,l.symm_apply_apply,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
      using hk (x,0)
  · intro y y' hy
    simpa only [← hy,l.symm_apply_apply,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
      using hk (0,y)

end Langlands.Endoscopy.Generic.Transverse
