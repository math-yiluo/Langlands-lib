import Langlands.Endoscopy.Weighted.ParabolicFaces
import Langlands.Endoscopy.Weighted.UnitParabolicProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.Endoscopy.Weighted.WeightProjectionProof

/-! # Parabolic descent on equisingular orbits by the faces of the weight: proof

The four parts of `ParabolicFacesStatement`. The orbital formula at the unit test gives
`OrbitUnitStatement`. Iwasawa integration with the face weight constant on the fibres of
`A\M × U × K → H\G`, the commutator change of variables and the normalized constant term of
the unit give `FaceIntegralStatement`. The weight descent `twistedWeight_eq_sum_descent`,
reindexed by the interval `[B, H]` and with `dDescent` identified with `dFrom`, gives
`FaceWeightStatement`. Linearity on the span gives `OrbitRowStatement`.
See `ParabolicFacesProof.md`. -/

noncomputable section
open MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.GMFamily Classical
open Langlands.Endoscopy.Weighted.OrbitalGerm Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w e u₁ u₂ u₃ u₄

section Character

/-- A character trivial on an open subgroup is continuous. -/
theorem continuous_units_of_trivial_on_open {G : Type u₁} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hK : IsOpen (K : Set G)) (ω : G →* ℂˣ)
    (h : ∀ k ∈ K, ω k = 1) : Continuous (fun g => (ω g : ℂ)) := by
  have hc : Continuous ω := by
    apply continuous_of_continuousAt_one ω
    have hev : (fun _ => (1 : ℂˣ)) =ᶠ[nhds (1 : G)] ω :=
      Filter.eventually_of_mem (hK.mem_nhds K.one_mem) (fun k hk => (h k hk).symm)
    rw [ContinuousAt, map_one]
    exact tendsto_const_nhds.congr' hev
  exact Units.continuous_val.comp hc

end Character

section Chart

variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {X : Type u₂} [TopologicalSpace X]
  {M : Type u₃} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
  [SecondCountableTopology M] {Y : Type u₄} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y}

/-- **Iwasawa integration with a face weight.** If the weight `v` on `H\G` is the weight `w` on
`A\M` composed with the Iwasawa coordinate `i(m) u k ↦ m`, the weighted orbital integral of `f`
on `G` is `(a · root(p))⁻¹` times the weighted orbital integral of the normalized constant term
on `M`. For `v = w = 1` this is the integral identity in the proof of `parabolicOrbit`. -/
theorem _root_.Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart.integral_weightedOrbit_mul
    (P : ParabolicChart B C)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (hI : P.Iwasawa dg dm) (p : Y) (A : Subgroup M) (H : Subgroup G)
    (l : OrbitMeasure dm A) (r : OrbitMeasure dg H)
    (e : A ≃ₜ* H) (he : ∀ a : A, (e a).val = P.i a.val) (hp : MeasurePreserving e l.dh r.dh)
    (hl : A ≤ C.centralizer p) (p' : X) (hp' : p' = P.j p) (hr : H ≤ B.centralizer p')
    (a : ℝ≥0) (hJ : P.Jacobian p a)
    (ω : G →* ℂˣ) (hω : Continuous (fun g => (ω g : ℂ))) (hU : P.U ≤ ω.ker)
    (f : SchwartzBruhat X) (f₀ : X → ℂ) (hf₀ : f.val = f₀)
    (ω' : M →* ℂˣ) (hω' : ω' = ω.comp P.i.toMonoidHom) (f₁ : Y → ℂ) (hf₁ : P.constant ω f = f₁)
    (v : LeftQuotient H → ℂ) (w : LeftQuotient A → ℂ)
    (hvw : ∀ m (u : P.U) (k : P.K),
      v (Quotient.mk _ (P.i m * (u.val * k.val))) = w (Quotient.mk _ m))
    (hf : Integrable (fun q => weightedOrbit B p' hr ω f₀ q * v q) r.ν) :
    ∫ q, weightedOrbit B p' hr ω f₀ q * v q ∂r.ν =
      ((a : ℂ) * (P.root p : ℂ))⁻¹ * ∫ q, weightedOrbit C p hl ω' f₁ q * w q ∂l.ν := by
  subst hp' hf₀ hω' hf₁
  classical
  by_cases hH : H ≤ ω.ker
  swap
  · have hA : ¬ A ≤ (ω.comp P.i.toMonoidHom).ker := by
      intro hA
      apply hH
      intro h hh
      obtain ⟨x, hx⟩ := e.surjective ⟨h, hh⟩
      have h1 : ω (P.i x.val) = 1 := hA x.property
      rw [← he x, hx] at h1
      exact h1
    simp only [weightedOrbit, hH, hA, ↓reduceDIte, Pi.zero_apply, zero_mul, integral_zero,
      mul_zero]
  have hA : A ≤ (ω.comp P.i.toMonoidHom).ker := by
    intro x hx
    have h1 : (e ⟨x, hx⟩).val ∈ H := (e ⟨x, hx⟩).property
    rw [he] at h1
    exact hH h1
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : l.ν.Regular := l.compat.regular
  have hν := P.quotientMeasure dg dm hI A H l r e he hp
  have hc : Continuous P.uk := by unfold ParabolicChart.uk; fun_prop
  have hqm : Measurable (quotientProductMap A H P.i P.uk (fun a => he a ▸ (e a).property)) :=
    (continuous_quotientProductMap A H P.i P.uk hc _).measurable
  set F : LeftQuotient H → ℂ := fun q => weightedOrbit B (P.j p) hr ω f.val q * v q with hF
  set q := quotientProductMap A H P.i P.uk (fun a => he a ▸ (e a).property) with hq
  have hFm : AEStronglyMeasurable F r.ν := hf.aestronglyMeasurable
  rw [hν] at hf hFm
  have hfi : Integrable (F ∘ q) (l.ν.prod (P.du.prod P.dk)) :=
    (integrable_map_measure hFm hqm.aemeasurable).mp hf
  have hamb : ∫ x, F x ∂r.ν = ∫ x, ∫ z, F (q (x, z)) ∂(P.du.prod P.dk) ∂l.ν := by
    rw [hν, integral_map hqm.aemeasurable hFm]
    exact integral_prod (F ∘ q) hfi
  have hconj : Continuous (fun z : G × X => B.conj z.1 z.2) := by
    unfold TwistedSpace.conj
    exact P.ambient.continuous_right.comp
      ((P.ambient.continuous_left.comp ((continuous_inv.comp continuous_fst).prodMk
        continuous_snd)).prodMk continuous_fst)
  have key : ∀ x : LeftQuotient A, ∫ z, F (q (x, z)) ∂(P.du.prod P.dk) =
      ((a : ℂ) * (P.root p : ℂ))⁻¹ *
        (weightedOrbit C p hl (ω.comp P.i.toMonoidHom) (P.constant ω f) x * w x) := by
    intro x
    induction x using Quotient.inductionOn with
    | h m =>
      let g : P.U × P.K → ℂ := fun z =>
        (ω z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j (C.conj m p)) z.1.val))
      have hg : Continuous g :=
        (hω.comp (continuous_subtype_val.comp continuous_snd)).mul
          (f.continuous.comp (hconj.comp ((continuous_subtype_val.comp continuous_snd).prodMk
            (P.ambient.continuous_right.comp (continuous_const.prodMk
              (continuous_subtype_val.comp continuous_fst))))))
      have hcm : Measurable (P.commutator (C.conj m p)) :=
        (((P.adU (C.conj m p)).symm.continuous.comp continuous_inv).mul continuous_id).measurable
      have h1 : ∀ z : P.U × P.K, F (q (Quotient.mk _ m, z)) =
          (ω (P.i m) : ℂ) * w (Quotient.mk _ m) *
            g (Prod.map (P.commutator (C.conj m p)) id z) := by
        intro z
        have h0 : F (q (Quotient.mk _ m, z)) =
            (ω (P.i m * (z.1.val * z.2.val)) : ℂ) *
              f (B.conj (P.i m * (z.1.val * z.2.val)) (P.j p)) *
                v (Quotient.mk _ (P.i m * (z.1.val * z.2.val))) := by
          simp only [F, weightedOrbit, hH, ↓reduceDIte]
          rfl
        have hu : ω z.1.val = 1 := hU z.1.property
        rw [h0, hvw, P.conj_iuk, map_mul, map_mul, hu, one_mul, Units.val_mul]
        simp only [g, Prod.map_fst, Prod.map_snd, id]
        ring
      have h2 : ∫ z, g (Prod.map (P.commutator (C.conj m p)) id z) ∂(P.du.prod P.dk) =
          ((a : ℝ) : ℂ)⁻¹ * ∫ z, g z ∂(P.du.prod P.dk) := by
        rw [← integral_map (hcm.prodMap measurable_id).aemeasurable hg.aestronglyMeasurable,
          ← Measure.map_prod_map _ _ hcm measurable_id, (hJ.2 m).1, Measure.map_id,
          Measure.prod_smul_left, integral_smul_measure]
        simp [ENNReal.toReal_inv, Complex.real_smul]
      simp_rw [h1]
      rw [integral_const_mul, h2]
      have h3 : weightedOrbit C p hl (ω.comp P.i.toMonoidHom) (P.constant ω f)
          (Quotient.mk _ m) = (ω (P.i m) : ℂ) *
            ((P.root (C.conj m p) : ℂ) * ∫ z, g z ∂(P.du.prod P.dk)) := by
        simp only [weightedOrbit, hA, ↓reduceDIte]
        rfl
      rw [h3, (hJ.2 m).2]
      have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hJ.1.ne'
      have hroot : (P.root p : ℂ) ≠ 0 := by exact_mod_cast (P.positive p).ne'
      field_simp
  rw [hamb]
  simp_rw [key]
  rw [integral_const_mul]

end Chart

/-- `OrbitUnitStatement`: the orbital formula at the hyperspecial unit test. -/
theorem orbitUnit : OrbitUnitStatement.{u,v} := by
  intro A J O v γ hrep
  obtain ⟨_, hJ, hrep⟩ := hrep
  have := O.sc
  have := O.t2
  obtain ⟨f, hf, -⟩ := parabolicUnit.{u,v} A J hJ
  simp only [UnitOrbit.value, UnitOrbit.density, Ordinary.r, ← hf]
  exact hrep f

/-- `FaceIntegralStatement`: weighted Iwasawa integration on one face. -/
theorem faceIntegral : FaceIntegralStatement.{u,v} := by
  intro A A' J J' O N v w hface hint
  obtain ⟨_, _, Q, i, a, hp, hi, hmp, hω, hU, hJac, hscale, hvw⟩ := hface
  have := O.sc
  have := O.t2
  have := O.lc
  have := N.sc
  have := N.t2
  have := N.lc
  have := J.measure.haar
  have := J'.measure.haar
  obtain ⟨f, hf, hconst⟩ := parabolicUnit.{u,v} A J Q.P.ambient
  have hωc : Continuous (fun g => (O.ω g : ℂ)) :=
    continuous_units_of_trivial_on_open J.measure.K J.measure.isOpen O.ω O.unramified
  have hkey := Q.P.integral_weightedOrbit_mul J.measure.μ J'.measure.μ Q.iwasawa N.p N.Z O.Z
    N.m O.m i hi hmp N.fixes O.p hp O.fixes a hJac O.ω hωc hU f _ hf N.ω hω _
    (hconst A' J' Q O.ω O.unramified) v w hvw hint
  rw [UnitOrbit.value, UnitOrbit.value]
  change O.scale * ∫ q, weightedOrbit J.space O.p O.fixes O.ω
      (J.coset.indicator fun _ => 1) q * v q ∂O.m.ν =
    N.scale * ∫ q, weightedOrbit J'.space N.p N.fixes N.ω
      (J'.coset.indicator fun _ => 1) q * w q ∂N.m.ν
  rw [hkey, hscale]
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hJac.1.ne'
  have hroot : (Q.P.root N.p : ℂ) ≠ 0 := by exact_mod_cast (Q.P.positive N.p).ne'
  field_simp

section Levi

variable {ι : Type w} [SemilatticeSup ι] [OrderBot ι]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal complement of `𝔞_M^B` in `𝔞_M^L` is `𝔞_B ∩ 𝔞_L^⊥`: inside `𝔞_M`, the
orthogonal complement of `𝔞_M ∩ 𝔞_B^⊥` is `𝔞_B`. -/
theorem _root_.Langlands.Endoscopy.Weighted.LeviSpaces.relative_inf_orthogonal_relative
    (D : LeviSpaces ι E) (B L : ι) :
    D.relative L ⊓ (D.relative B)ᗮ = D.flat B ⊓ (D.flat L)ᗮ := by
  have hB0 : D.flat B ≤ D.flat ⊥ := D.antitone bot_le
  unfold LeviSpaces.relative
  apply le_antisymm
  · intro x hx
    obtain ⟨hxL, hxB⟩ := Submodule.mem_inf.mp hx
    obtain ⟨hx0, hxL⟩ := Submodule.mem_inf.mp hxL
    refine Submodule.mem_inf.mpr ⟨?_, hxL⟩
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hB0] at hx0
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx0
    have hzB : z ∈ (D.flat B)ᗮ := (Submodule.mem_inf.mp hz).1
    have hzrel : z ∈ D.flat ⊥ ⊓ (D.flat B)ᗮ :=
      Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hz).2, hzB⟩
    have h1 : ⟪z, y + z⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hxB z hzrel
    rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal hy hzB, zero_add] at h1
    rw [inner_self_eq_zero.mp h1, add_zero]
    exact hy
  · intro x hx
    obtain ⟨hxB, hxL⟩ := Submodule.mem_inf.mp hx
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hB0 hxB, hxL⟩, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact Submodule.inner_left_of_mem_orthogonal hxB (Submodule.mem_inf.mp hu).2

/-- On the interval, the relative determinant `dFrom` is the descent coefficient
`d_B^H(R, T)` of `𝔞_B ∩ 𝔞_R^⊥ ⊕ 𝔞_B ∩ 𝔞_T^⊥ → 𝔞_B ∩ 𝔞_H^⊥`. -/
theorem _root_.Langlands.Endoscopy.Weighted.LeviSpaces.dFrom_eq_dDescent (D : LeviSpaces ι E)
    {B H R T : ι} (hBR : B ≤ R) (hRH : R ≤ H) (hBT : B ≤ T) (hTH : T ≤ H) :
    D.dFrom B H R T = dDescent (D.flat R) (D.flat H) (D.flat B) (D.flat T) := by
  simp only [LeviSpaces.dFrom, hBR, hBT, hRH, hTH, and_self, ↓reduceIte]
  rw [dDescent, D.relative_inf_orthogonal_relative B R, D.relative_inf_orthogonal_relative B T,
    D.relative_inf_orthogonal_relative B H]

end Levi

/-- `FaceWeightStatement`: the weight descent of `twistedWeight_eq_sum_descent` with the same
root arrangement, reindexed by the interval `[B, H]`. -/
theorem faceWeight : FaceWeightStatement.{u,w,e} := by
  intro ι _ _ _ E _ _ _ D B H R hBR hRH X Y x
  have hRB : D.flat R ≤ D.flat B := D.antitone hBR
  have h := twistedWeight_eq_sum_descent weightHull.{e}
    WeightProjection.weightProjection.{e} Y.roots Y.middle
    Y.roots Y.base hRB le_rfl (Y.positive x) (Y.positive' x) (Y.projection x) Y.transverse
  rw [FaceHeights.full, h, descentWeight, Y.center]
  have himage : (Finset.univ.filter fun T => B ≤ T ∧ T ≤ H).image D.flat =
      leviSpaces Y.Φ (D.flat B) := by
    ext L
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Y.interval L,
      and_assoc]
  rw [← himage, Finset.sum_image (fun T _ T' _ hTT' => D.injective hTT'), Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with hT
  · rw [D.dFrom_eq_dDescent hBR hRH hT.1 hT.2]
    rfl
  · have hn : ¬(B ≤ R ∧ B ≤ T ∧ R ≤ H ∧ T ≤ H) := fun h => hT ⟨h.2.1, h.2.2.2⟩
    simp [LeviSpaces.dFrom, hn]

/-- `OrbitRowStatement`: on each orbital row the unit value of the ambient distribution is the
`dFrom`-combination of the Levi unit values; both sides are linear, hence they agree on the
span. -/
theorem orbitRow : OrbitRowStatement.{u,v,w,e} := by
  intro ι _ _ _ E _ _ _ D B H R hBR hRH A A' J K z hz
  let L₁ : (Dist A × Dist A') →ₗ[ℂ] ℂ := J.r ∘ₗ LinearMap.fst ℂ (Dist A) (Dist A')
  let L₂ : (Dist A × Dist A') →ₗ[ℂ] ℂ :=
    ∑ T, (D.dFrom B H R T : ℂ) • ((K T).r ∘ₗ LinearMap.snd ℂ (Dist A) (Dist A'))
  have hrow : Set.EqOn L₁ L₂ (orbitRows D B H R J K) := by
    rintro ⟨γ, γ'⟩ ⟨O, Y, hrep, hT⟩
    simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [orbitUnit.{u,v} A J O Y.full γ hrep, UnitOrbit.value]
    have hdens : O.density Y.full =
        fun q => ∑ T, (D.dFrom B H R T : ℂ) * O.density (Y.face T) q := by
      funext q
      simp only [UnitOrbit.density, faceWeight.{u,w,e} ι E D B H R hBR hRH _ Y q,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      ring
    have hint : ∀ T ∈ (Finset.univ : Finset ι),
        Integrable (fun q => (D.dFrom B H R T : ℂ) * O.density (Y.face T) q) O.m.ν := by
      intro T _
      by_cases hd : D.dFrom B H R T = 0
      · simp only [hd, Complex.ofReal_zero, zero_mul]
        exact integrable_zero _ _ _
      · exact ((hT T hd).1).const_mul _
    rw [hdens, integral_finsetSum _ hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hd : D.dFrom B H R T = 0
    · simp [hd]
    obtain ⟨hTi, N, w, hface, hrepN⟩ := hT T hd
    rw [integral_const_mul, orbitUnit.{u,v} A' (K T) N w γ' hrepN,
      ← faceIntegral.{u,v} A A' J (K T) O N (Y.face T) w hface hTi, UnitOrbit.value]
    ring
  have := LinearMap.eqOn_span hrow hz
  simpa only [L₁, L₂, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using this

/-- **Equisingular descent by parabolic faces** (`ParabolicFacesStatement`). -/
theorem parabolicFaces : ParabolicFacesStatement.{u,v,w,e} :=
  ⟨orbitUnit, faceIntegral, faceWeight, orbitRow⟩

end Langlands.Endoscopy.Weighted.Unramified
