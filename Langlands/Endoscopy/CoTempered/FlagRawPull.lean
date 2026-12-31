import Langlands.Endoscopy.CoTempered.FlagRaw
import Langlands.Endoscopy.GenericIntertwining.ConjugateComparison

/-! # Bringing an individual unnormalized operator back to the original Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
open GenericIntertwining Mixed MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {D E : Parabolic G} {x : Lift D E}
  {P Q : LeviParabolic D.M} {U W : LeviParabolic E.M}
  (h : x.Transports P U) (h' : x.Transports Q W)

/-- Remove the left translations by the preceding representative. The action
at the step may be identified with the conjugate action by an equality. -/
def pullEntry {π : Representation ℂ D.M V} {σ : Representation ℂ E.M V}
    (e : σ = x.act π)
    (T : (U.toParabolic.ind σ).IntertwiningMap (W.toParabolic.ind σ)) :
    (P.toParabolic.ind π).IntertwiningMap (Q.toParabolic.ind π) := by
  subst σ
  exact (h'.leftEquiv π).symm.toIntertwiningMap.comp
    (T.comp (h.leftEquiv π).toIntertwiningMap)

theorem pullEntry_apply {π : Representation ℂ D.M V}
    (T : (U.toParabolic.ind (x.act π)).IntertwiningMap (W.toParabolic.ind (x.act π)))
    (v : P.toParabolic.sections π) :
    pullEntry h h' (π := π) rfl T v = (h'.leftEquiv π).symm (T (h.leftEquiv π v)) := rfl

private theorem apply_sum {Y Z : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] (e : Y ≃ₗ[ℂ] Z) {n : ℕ} (a : Fin n → ℂ)
    (v : Fin n → Y) {d : ℂ} {y : Y} (hy : d • y = ∑ i, a i • v i) :
    d • e y = ∑ i, a i • e (v i) := by
  simpa only [map_sum,map_smul] using congrArg e hy

theorem pullEntry_meromorphic {b : ℕ+} {k : ℕ} {K : Subgroup G} (hx : x.rep ∈ K)
    {π : Parameters b k → Representation ℂ D.M V}
    {σ : Parameters b k → Representation ℂ E.M V}
    (e : ∀ p, σ p = x.act (π p))
    {T : ∀ p, (U.toParabolic.ind (σ p)).IntertwiningMap (W.toParabolic.ind (σ p))}
    (m : MeromorphicPair K U W σ T) :
    MeromorphicPair K P Q π (fun p => pullEntry h h' (e p) (T p)) := by
  have eq : σ = fun p => x.act (π p) := funext e
  subst σ
  obtain ⟨d,hd,hn,hm⟩ := m
  refine ⟨d,hd,hn,fun f hf => ?_⟩
  obtain ⟨n,a,v,ha,hv,hT⟩ := hm (fun p => h.leftEquiv (π p) (f p)) (h.flat_left hx hf)
  refine ⟨n,a,fun i p => (h'.leftEquiv (π p)).symm (v i p),ha,
    fun i => h'.flat_left_symm hx (hv i),fun p hp => ?_⟩
  exact apply_sum (h'.leftEquiv (π p)).symm.toLinearEquiv
    (fun i => a i p) (fun i => v i p) (hT p hp)

/-- A change of variables in the reverse direction uses the same map of
measures as the forward change. -/
theorem pullEntry_realizes
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] [BorelSpace (WeylQuotient P.N Q.N 1)]
    [MeasurableSpace (WeylQuotient U.N W.N 1)] [BorelSpace (WeylQuotient U.N W.N 1)]
    {π : Representation ℂ D.M V} {σ : Representation ℂ E.M V} (e : σ = x.act π)
    (φ : WeylQuotient P.N Q.N 1 ≃ₜ WeylQuotient U.N W.N 1)
    (hφ : ∀ y : Q.N, φ (Quotient.mk _ y) =
      Quotient.mk _ (⟨x.rep * (y : G) * x.rep⁻¹, (h'.radical _).mp y.property⟩ : W.N))
    {μ : Measure (WeylQuotient P.N Q.N 1)}
    {T : (U.toParabolic.ind σ).IntertwiningMap (W.toParabolic.ind σ)}
    (ht : U.Realizes W σ (μ.map φ) T) :
    P.Realizes Q π μ (pullEntry h h' e T) := by
  subst σ
  intro f g
  obtain ⟨F,hF,hint⟩ := ht (h.conjugator.left π f) (x.rep * g)
  refine ⟨fun z => F (φ z),?_,?_⟩
  · intro y
    dsimp only
    rw [hφ,hF,h.conjugator_left_eval]
    congr 1
    change x.rep⁻¹ * (1⁻¹ * (x.rep * (y : G) * x.rep⁻¹) * (x.rep * g)) = 1⁻¹ * (y : G) * g
    group
  · rw [pullEntry_apply]
    change HasIntegral π μ (fun z => F (φ z))
      (Q.toParabolic.eval π ((h'.conjugator.left π).symm (T (h.conjugator.left π f))) g)
    rw [h'.conjugator_left_symm_eval]
    apply (hasIntegral_map_equiv_iff (ρ := π) φ.toMeasurableEquiv μ F _).mp
    exact (hasIntegral_comp_continuousMulEquiv_iff π x.levi.symm (μ.map φ) F _).mp hint

end Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
