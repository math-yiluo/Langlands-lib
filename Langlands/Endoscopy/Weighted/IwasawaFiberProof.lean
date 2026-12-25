import Langlands.Endoscopy.Weighted.IwasawaFiber
import Langlands.Endoscopy.Weighted.IwasawaChangeProof

/-! # The inner orbital integrals in centralizer descent: proof -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

attribute [local instance] twistedHeightTopology radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y w z

section Height

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine L.X.left] [IsTopologicalGroup (rationalPoints G)]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The chamber heights are constant on the open cosets `x K` of the level. -/
theorem _root_.Langlands.Endoscopy.Weighted.TwistedHeightData.isLocallyConstant_height (T : TwistedHeightData B U L R a) :
    IsLocallyConstant T.height := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (U.K : Set (rationalPoints G)),
    U.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp [U.K.one_mem]
  · intro y hy
    calc T.height y = T.height (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
      _ = T.height x := T.height_right x hy

end Height

/-- Reduction of `IwasawaFiberStatement` to the pointwise comparison of weights
in `IwasawaChangeStatement`. -/
theorem iwasawaFiber_of_iwasawaChange (hC : IwasawaChangeStatement.{e,t,v,y}) :
    IwasawaFiberStatement.{t,m,e,v,y,w,z} := by
  intro F _ _ _ _ I _ S G M D MD _ _ _ _ _ _ _ _ X Y _ _ B U BD UD E _ _ _ R' R b a C
    hR' hb hR ha hba D₀ f hf Ω _ β α c hβ t Z H A P j hj g ν hpos hv hpieces
  choose W hW using hpieces
  have hjc : Continuous (C.j : rationalPoints D → rationalPoints G) := by
    have he : (C.j : rationalPoints D → rationalPoints G) = fun x => (j x).val :=
      funext fun x => (hj x).symm
    rw [he]
    exact continuous_subtype_val.comp j.continuous
  -- Each chart gives a summand, with the separated pointwise weight.
  have key : ∀ Q (hQ : Q ∈ faces R' b) J (hJ : J ∈ D₀.support Q),
      (W Q hQ J hJ).integrand ∈ parabolicTerms.{t,m,e,t,y,w,z} S A ν P.δ ∧
      (W Q hQ J hJ).ω = P.ω.comp C.j ∧
      ∀ᶠ h in 𝓝[positions F S] 1, ∀ x : rationalPoints D,
        (W Q hQ J hJ).f (BD.conj x ((W Q hQ J hJ).p h)) = P.f (B.conj (C.j x * g) (P.p h)) ∧
        (P.f (B.conj (C.j x * g) (P.p h)) ≠ 0 → ∀ p : Finset E → E,
          ProjectsOnFaces R' b (C.twisted.height (C.j x * g) - C.twisted.height (C.j x)) p →
          (W Q hQ J hJ).v h x =
            f Q (p Q) * retainedWeight R a (C.centralizer.height x) α (t h)
              (D₀.selected Q J)) := by
    intro Q hQ J hJ
    obtain ⟨L, _, T, N, _, _, _, _, _, _, _, _, Y₀, _, _, B₀, A₀, K, W₀, φ, hrest⟩ :=
      hW Q hQ J hJ
    dsimp only at hrest
    obtain ⟨hcoarse, hν, hWf, hWω, hωc, hU, hK, hW₀f, hW₀ω, hcover, hlnk, hrad, hev⟩ := hrest
    have hc : Continuous fun k : K.P.K => f Q (T.height (C.j k.val * g) Q : E) :=
      ((T.isLocallyConstant_height.comp_continuous
        ((hjc.comp continuous_subtype_val).mul continuous_const)).comp
          fun H => f Q (H Q : E)).continuous
    refine ⟨⟨Y, inferInstance, inferInstance, BD, W Q hQ J hJ, ?_,
      hev.mono fun h hh => ⟨hh.1, hh.2.2.2.1⟩, rfl⟩, hWω, ?_⟩
    · exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, Y₀, inferInstance, inferInstance, B₀, A₀,
        K, W₀, φ, _, hν, hWf, hωc, hU, hc, hW₀f, hW₀ω, hcover,
        hev.mono fun h hh => ⟨hh.2.1, hh.2.2.1, fun r n k hne => (hh.2.2.2.2.2 r n k hne).1⟩⟩
    · refine hev.mono fun h hh => fun x => ⟨hh.2.2.2.2.1 x, fun hf0 p hp => ?_⟩
      obtain ⟨l, n, k, rfl⟩ := hlnk x
      have hne : (W Q hQ J hJ).f (BD.conj (K.P.i l * (n.val * k.val)) ((W Q hQ J hJ).p h)) ≠ 0 :=
        by rw [hh.2.2.2.2.1]; exact hf0
      obtain ⟨hv₁, hv₂⟩ := hh.2.2.2.2.2 l n k hne
      obtain ⟨hpos₁, hpos₂, hpos₃⟩ := hpos (K.P.i l * (n.val * k.val))
      obtain ⟨hpQ, hret⟩ := ((hC F C hR' hb hR ha hba D₀ f hf Ω β α c hβ (t h)
        (K.P.i l * (n.val * k.val)) g hpos₁ hpos₂ hpos₃).2 p hp).2 Q hQ J hJ T hcoarse
        (K.P.i l) n.val k.val (mul_assoc _ _ _).symm (hK k.property) (hrad l n).1 (hrad l n).2
      rw [hv₁, hv₂, hpQ, hret, mul_comm]
  -- The expansion of the fiber.
  let d : Finset E → Submodule ℝ E → ℂ := fun Q J =>
    (dDescent b (centralSpace (leviRoots R' Q)) a J : ℂ)
  refine ⟨∑ Q ∈ (faces R' b).attach, ∑ J ∈ (D₀.support Q.1).attach,
    ((P.ω g : ℂ) * d Q.1 J.1) • (W Q.1 Q.2 J.1 J.2).integrand, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun Q _ => Submodule.sum_mem _ fun J _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (key Q.1 Q.2 J.1 J.2).1)
  have hall : ∀ᶠ h in 𝓝[positions F S] 1, ∀ Q : faces R' b, ∀ J : D₀.support Q.1,
      ∀ x : rationalPoints D,
        (W Q.1 Q.2 J.1 J.2).f (BD.conj x ((W Q.1 Q.2 J.1 J.2).p h)) =
          P.f (B.conj (C.j x * g) (P.p h)) ∧
        (P.f (B.conj (C.j x * g) (P.p h)) ≠ 0 → ∀ p : Finset E → E,
          ProjectsOnFaces R' b (C.twisted.height (C.j x * g) - C.twisted.height (C.j x)) p →
          (W Q.1 Q.2 J.1 J.2).v h x =
            f Q.1 (p Q.1) * retainedWeight R a (C.centralizer.height x) α (t h)
              (D₀.selected Q.1 J.1)) := by
    refine Filter.eventually_all.2 fun Q => Filter.eventually_all.2 fun J => ?_
    exact (key Q.1 Q.2 J.1 J.2).2.2
  filter_upwards [hv, hall] with h hvh hallh
  funext q
  set x : rationalPoints D := q.out with hxdef
  have hint : ∀ Q (hQ : Q ∈ faces R' b) J (hJ : J ∈ D₀.support Q),
      (W Q hQ J hJ).integrand h q = (W Q hQ J hJ).f (BD.conj x ((W Q hQ J hJ).p h)) *
        ((W Q hQ J hJ).ω x : ℂ) * (W Q hQ J hJ).v h x := by
    intro Q hQ J hJ
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have hlhs : outerFiber j (P.integrand h) g q =
      P.f (B.conj (C.j x * g) (P.p h)) * (P.ω (C.j x * g) : ℂ) * P.v h (C.j x * g) := by
    unfold outerFiber
    rw [hj]
    rfl
  rw [hlhs, Finset.sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hf0 : P.f (B.conj (C.j x * g) (P.p h)) = 0
  · rw [hf0, zero_mul, zero_mul]
    refine (Finset.sum_eq_zero fun Q _ => Finset.sum_eq_zero fun J _ => ?_).symm
    rw [hint, (hallh Q J x).1, hf0, zero_mul, zero_mul, mul_zero]
  obtain ⟨⟨p, hp⟩, hsum⟩ := hC F C hR' hb hR ha hba D₀ f hf Ω β α c hβ (t h) x g
    (hpos x).1 (hpos x).2.1 (hpos x).2.2
  rw [hvh x hf0, (hsum p hp).1]
  have hterm : ∀ (Q : faces R' b) (J : D₀.support Q.1),
      (P.ω g : ℂ) * d Q.1 J.1 * (W Q.1 Q.2 J.1 J.2).integrand h q =
        (P.ω g : ℂ) * d Q.1 J.1 * (P.f (B.conj (C.j x * g) (P.p h)) * (P.ω (C.j x) : ℂ) *
          (f Q.1 (p Q.1) * retainedWeight R a (C.centralizer.height x) α (t h)
            (D₀.selected Q.1 J.1))) := by
    intro Q J
    rw [hint, (hallh Q J x).1, (hallh Q J x).2 hf0 p hp, (key Q.1 Q.2 J.1 J.2).2.1]
    rfl
  refine Eq.trans ?_ (Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun J _ =>
    (hterm Q J).symm)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun Q _ => (Finset.sum_attach (D₀.support Q.1)
    (fun J => (P.ω g : ℂ) * d Q.1 J * (P.f (B.conj (C.j x * g) (P.p h)) * (P.ω (C.j x) : ℂ) *
      (f Q.1 (p Q.1) * retainedWeight R a (C.centralizer.height x) α (t h)
        (D₀.selected Q.1 J))))).symm)
  refine Eq.trans ?_ (Finset.sum_attach (faces R' b) (fun Q => ∑ J ∈ D₀.support Q,
    (P.ω g : ℂ) * d Q J * (P.f (B.conj (C.j x * g) (P.p h)) * (P.ω (C.j x) : ℂ) *
      (f Q (p Q) * retainedWeight R a (C.centralizer.height x) α (t h)
        (D₀.selected Q J))))).symm
  rw [map_mul, Units.val_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [d]
  ring

/-- **The inner orbital integrals in centralizer descent.** -/
theorem iwasawaFiber : IwasawaFiberStatement.{t,m,e,v,y,w,z} :=
  iwasawaFiber_of_iwasawaChange iwasawaChange

end Langlands.Endoscopy.Weighted.Unramified
