import Langlands.Stabilization.Local.InductionTrace
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.Representation.FiniteImageSplitting

/-! # Computing the induced trace on fixed sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.InductionTrace

open GroupScheme Endoscopy.SimultaneousTransfer Weighted WeightedPadic Spectral
open BaseChange HarmonicAnalysis FiniteImageSplitting InductionKernel
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

private theorem weights {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (dk : Measure K) [IsFiniteMeasure dk] (ω : K → ℂ) (hω : Continuous ω)
    (U : OpenSubgroup K) :
    ∃ (I : Type) (_ : Fintype I) (r : I → K) (c : I → ℂ),
      ∀ b : K → ℂ, (∀ k t, t ∈ U → b (k * t) = b k) →
        (∫ k, ω k * b k ∂dk) = ∑ i, c i * b (r i) := by
  let I := K ⧸ U.toSubgroup
  let q : K → I := QuotientGroup.mk
  let : DiscreteTopology I := QuotientGroup.discreteTopology U.isOpen
  let : Finite I := finite_of_compact_of_discrete
  let : Fintype I := Fintype.ofFinite I
  let r : I → K := Quotient.out
  let W (i : I) := (q ⁻¹' {i}).indicator ω
  have hw (i : I) : Integrable (W i) dk := by
    have ho : IsOpen (q ⁻¹' {i}) :=
      (isOpen_discrete _).preimage QuotientGroup.continuous_mk
    exact (hω.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      ho.measurableSet
  refine ⟨I, inferInstance, r, fun i => ∫ k, W i k ∂dk, ?_⟩
  intro b hb
  have hf (k : K) : b k = b (r (q k)) := by
    have h : q (r (q k)) = q k := QuotientGroup.out_eq' _
    have ht : (r (q k))⁻¹ * k ∈ U := QuotientGroup.eq.mp h
    simpa only [mul_inv_cancel_left] using hb (r (q k)) _ ht
  have hsum : (fun k => ω k * b k) = fun k => ∑ i, W i k * b (r i) := by
    funext k
    rw [Finset.sum_eq_single_of_mem (q k) (Finset.mem_univ _)]
    · rw [hf k, show W (q k) k = ω k from Set.indicator_of_mem (by simp) _]
    · intro i _ hi
      have hn : k ∉ q ⁻¹' {i} := fun h => hi (Eq.symm h)
      rw [show W i k = 0 from Set.indicator_of_notMem hn _, zero_mul]
  rw [hsum, integral_finsetSum _ (fun i _ => (hw i).mul_const (b (r i)))]
  simp only [integral_mul_const]

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (L : SourceLevi X M) (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)
    (P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0))
    (ν : RealTorus Λ)

private def ev (x : rationalPoints X.G) : sections L e τ 0 →ₗ[ℂ] τ.π where
  toFun w := (R ν w).val x
  map_add' a b := by rw [map_add]; rfl
  map_smul' a b := by rw [map_smul]; rfl

private theorem separate (a b : sections L e τ 0)
    (h : ∀ x (ℓ : τ.π →ₗ[ℂ] ℂ), ℓ (ev L e τ R ν x a) = ℓ (ev L e τ R ν x b)) : a = b := by
  apply (R ν).injective
  apply Subtype.ext
  funext x
  apply Module.eval_apply_injective ℂ
  exact LinearMap.ext (h x)

private theorem entry_trace {W : Type u} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (b : SchwartzBruhat (rationalPoints M.G))
    (p : τ.π →ₗ[ℂ] W) (q : W →ₗ[ℂ] τ.π) (h : entry e τ ν b = q.comp p) :
    LinearMap.trace ℂ W (p.comp q) = τ.traceAt e ν b := by
  let D := heightCoordinates (twistedHeight M.α) e 0
  let b' := heightMultiply D.linear D.loc D.origin (fun y => phase y ν) b
  let A := Character.finiteRankIntegratedAction M.D.dg τ.π.representation τ.admissible b'
  symm
  refine (imaginaryTrace_eq_heightMultiply D.linear D.loc D.origin M.D.dg τ.π.representation
    τ.admissible τ.A.toLinearMap ν b).trans ?_
  exact FiniteRankEnd.trace_eq_of_factorization
    ⟨A.val.comp τ.A.toLinearMap, A.property.comp_right _⟩ p q h

theorem inductionTrace : Statement.{u} := by
  intro hi he hk F _ _ _ _ _ X M L E _ _ Λ e τ _ _ _ R P _ hP ν f g hg
  obtain ⟨B, hB, -⟩ := (he L f).2.1
  obtain ⟨⟨J, -, hx, hy⟩, -, hd⟩ := (he L f).2.2 B hB
  obtain ⟨col, hc, ha⟩ := hk he hi L e τ R P hP ν f B hB
  let T := P.integrated X.D.dg ν f
  let W := fixedVectors (P.ρ ν) J.toSubgroup
  have : FiniteDimensional ℂ W := (P.admissible ν).2 J
  have hcol (k : L.L.chart.K) (v : τ.π) : col k v ∈ W := by
    apply FiniteImageSplitting.mem_fixedVectors_iff.mpr
    intro t ht
    apply (R ν).injective
    apply Subtype.ext
    funext x
    rw [hP.1, hc, hc, hx x k t ht]
  have hT : T.val.range ≤ W := by
    rintro _ ⟨w, rfl⟩
    apply FiniteImageSplitting.mem_fixedVectors_iff.mpr
    intro t ht
    apply separate L e τ R ν
    intro x ℓ
    change ℓ ((R ν (P.ρ ν t (T.val w))).val x) = ℓ ((R ν (T.val w)).val x)
    rw [hP.1, show T = P.integrated X.D.dg ν f from rfl, ha, ha]
    apply integral_congr_ae
    filter_upwards with k
    rw [hc, hc, hx x k t ht]
  let U := OpenSubgroup.comap L.L.chart.K.subtype continuous_subtype_val J
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  obtain ⟨I, hI, r, c, hs⟩ := weights L.L.chart.dk (fun k => (X.D.ω k.val : ℂ))
    (X.D.continuous.comp continuous_subtype_val) U
  let p (k : L.L.chart.K) := (col k).codRestrict W (hcol k)
  let q (k : L.L.chart.K) := (ev L e τ R ν k.val).comp W.subtype
  have hop : FiniteRankEnd.onSubspace T.val W hT = ∑ i, c i • (p (r i)).comp (q (r i)) := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply separate L e τ R ν
    intro x ℓ
    let ψ := (ℓ.comp (ev L e τ R ν x)).comp W.subtype
    change ℓ ((R ν (T.val w.val)).val x) =
      ψ ((∑ i, c i • (p (r i)).comp (q (r i))) w)
    rw [show T = P.integrated X.D.dg ν f from rfl, ha]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    apply hs (fun k => ℓ ((R ν (col k ((R ν w.val).val k.val))).val x))
    intro k t ht
    have hh : P.ρ ν t.val w.val = w.val :=
      FiniteImageSplitting.mem_fixedVectors_iff.mp w.property t.val ht
    have hw : (R ν w.val).val (k * t).val = (R ν w.val).val k.val := by
      exact (hP.1 ν t.val w.val k.val).symm.trans (by rw [hh])
    rw [hw, hc, hc, hy x k t ht]
  have hdiag : g = ∑ i, c i • B (r i).val (r i) := by
    apply Subtype.ext
    funext m
    rw [hg, hd, Submodule.coe_sum, Finset.sum_apply]
    apply hs (fun k => B k.val k m)
    intro k t ht
    change B (k.val * t.val) (k * t) m = _
    rw [hx k.val (k * t) t.val ht, hy k.val k t ht]
  change FiniteRankEnd.trace T = _
  rw [FiniteRankEnd.trace_eq_subspace T W hT, hop, hdiag, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  apply congrArg (c i • ·)
  exact entry_trace e τ ν (W := W) (B (r i).val (r i)) (p (r i)) (q (r i))
    (LinearMap.ext fun v => (hc (r i) v (r i).val).symm)

end Langlands.Stabilization.Local.InductionTrace
