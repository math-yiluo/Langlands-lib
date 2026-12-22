import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDescent

/-! # Comparison of normalized values from meromorphic tests on both charts -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component

open Langlands.RealReductive Langlands.Archimedean Filter _root_.Topology
open scoped _root_.Topology

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] {R : RealReductiveGroup 𝔸 H}
  {P Q S : ParabolicPair R} {c : Component H G} {U : Subgroup H} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {D : Option (σ.Space →L[ℂ] σ.Space)}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {D' : Option (τ.Space →L[ℂ] τ.Space)}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {r C : ℂ → ℂ} {V : Set ℂ} {s : ℂ}

theorem Reflects.atParam (h : c.Reflects σ D) (x : P.ComplexDual) : c.FlatAt σ D x :=
  fun A hA => ⟨(h A hA).1, (h A hA).2 x⟩

/-- Read a family on the two full inductions at their fixed parameters. -/
def chartPicture (hp : ∀ z, c.FlatAt σ D (p z)) (hq : ∀ z, c.FlatAt τ D' (q z))
    (T : ∀ z, (c.induction P σ (p z) D).IntertwiningMap (c.induction Q τ (q z) D')) (z : ℂ) :
    c.induced P σ (p 0) D →ₗ[ℂ] c.induced Q τ (q 0) D' :=
  picture (hp 0) (hp z) (hq 0) (hq z) (T z)

theorem res_chartPicture (hp : ∀ z, c.FlatAt σ D (p z)) (hq : ∀ z, c.FlatAt τ D' (q z))
    (T : ∀ z, (c.induction P σ (p z) D).IntertwiningMap (c.induction Q τ (q z) D'))
    (z : ℂ) (F : c.induced P σ (p 0) D) (b : Bool) :
    c.res _ D' b (chartPicture hp hq T z F) =
      flatTransport τ (q z) (q 0) (c.res _ D' b (T z (flat (hp 0) (hp z) F))) :=
  res_flat (hq z) (hq 0) _ _

/-- The two operator families have the same normalization on both charts.
Regularity concerns the normalized family at the point of specialization. -/
structure ChartRegularity (hp : ∀ z, c.FlatAt σ D (p z)) (hq : ∀ z, c.FlatAt τ D' (q z))
    (J N : ∀ z, (c.induction P σ (p z) D).IntertwiningMap (c.induction Q τ (q z) D'))
    (r : ℂ → ℂ) (V : Set ℂ) : Prop where
  mero : c.BothTested (chartPicture hp hq J) (fun f => MeromorphicOn f V)
  regular : c.BothTested (chartPicture hp hq N) (fun f => ContinuousAt f 0)
  normalization : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ F, J z F = r z • N z F

private theorem specialize_difference {A B X Y : ℂ → ℂ}
    (h : A =ᶠ[𝓝[≠] s] B) (hA : MeromorphicOn A V) (hB : MeromorphicOn B V)
    (hC : MeromorphicOn C V) (hv : IsPreconnected V) (hs : s ∈ V) (hz : 0 ∈ V)
    (ha : A =ᶠ[𝓝[≠] (0 : ℂ)] r * X) (hb : B =ᶠ[𝓝[≠] (0 : ℂ)] r * Y)
    (hl : Tendsto (C * r) (𝓝[≠] 0) (𝓝 1)) (hx : ContinuousAt X 0) (hy : ContinuousAt Y 0) :
    X 0 = Y 0 := by
  have hg : LocalCoefficientGerm C 0 (A - B) s := by
    filter_upwards [h] with z he
    simp only [LocalCoefficientAt, Pi.sub_apply, he, sub_self, mul_zero, Pi.zero_apply]
  have hg' := hg.continueOn hv hs hz hC (MeromorphicOn.const 0) (hA.sub hB)
  apply sub_eq_zero.mp
  exact hg'.specialize_one (R := X - Y) (by
    filter_upwards [ha, hb] with z he hf
    simp only [Pi.sub_apply, he, hf, Pi.mul_apply, mul_sub]) hl continuousAt_const (hx.sub hy)

variable {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {w : WeylLift S Q}
    {t : ℂ → S.ComplexDual} {J N : ∀ z, w.Operator δ (t z)}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind S δ (t z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act δ) (w.parameter (t z)))}
    {E : Option ((w.act δ).Space →L[ℂ] (w.act δ).Space)}
    {hp : ∀ z, c.FlatAt σ D (p z)} {ht : ∀ z, c.FlatAt (w.act δ) E (w.parameter (t z))}
    {J' N' : ∀ z, (c.induction P σ (p z) D).IntertwiningMap
      (c.induction Q (w.act δ) (w.parameter (t z)) E)}

/-- Agreement near a convergence point, tested through the fixed source chart,
determines restriction at zero even when the unnormalized operators have poles. -/
theorem ChartRegularity.restrict_finite (h : ChartRegularity hp ht J' N' r V)
    (hc : w.Chamber δ t J N Ω Ωw C r s V) (hh : w.HilbertTests δ t J N V)
    (hv : IsPreconnected V) (hz : 0 ∈ V) {F : c.induced P σ (p 0) D}
    (hF : ∀ b, c.res _ D b F ∈ kFiniteVectors (Ind P σ (p 0)) R.maximalCompact)
    {f : S.normalizedInductionSmooth δ (t 0)} (hf : f ∈ kFiniteVectors (Ind S δ (t 0)) R.maximalCompact)
    (b : Bool) (he : ∀ᶠ z in 𝓝[≠] s,
      c.res _ E b (J' z (flat (hp 0) (hp z) F)) = J z (flatTransport δ (t 0) (t z) f)) :
    c.res _ E b (N' 0 F) = N 0 f := by
  apply embed_injective (w.act δ) (w.parameter (t 0))
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have eq := specialize_difference (hA := h.mero F hF b L) (hB := hh.mero f hf L)
    (s := s) (X := fun z => L (Q.normalizedInductionEmbed (w.act δ) (w.parameter (t 0))
      (c.res _ E b (chartPicture hp ht N' z F))))
    (Y := pictureCoefficient (t 0) (w.parameter (t 0)) N f L)
    (by filter_upwards [he] with z hz'
        rw [res_chartPicture hp ht J' z F b, hz']
        rfl)
    hc.mero hv hc.start hz
    (by filter_upwards [h.normalization] with z hn
        simp only [res_chartPicture hp ht J' z F b, res_chartPicture hp ht N' z F b,
          hn, map_smul, Pi.mul_apply, smul_eq_mul])
    (by filter_upwards [hc.normalization] with z hn
        simp only [pictureCoefficient, inPicture_apply, hn, map_smul, Pi.mul_apply, smul_eq_mul])
    hc.limit (h.regular F hF b L) (hh.regular f hf L)
  simpa only [res_chartPicture hp ht N' 0 F b, flatTransport_self, flat_self,
    pictureCoefficient, inPicture_base] using eq

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
