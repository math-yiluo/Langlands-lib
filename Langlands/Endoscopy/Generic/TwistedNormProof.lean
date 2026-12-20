import Langlands.Endoscopy.Generic.TwistedNorm
import Langlands.Endoscopy.Generic.CompactTraceProof
import Langlands.Representation.Whittaker.MultiplicityOneProof
import Langlands.Endoscopy.Tempered.GermDilationProof

/-! # Twisted character evaluation on isolating tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke BaseChange
open scoped _root_.Topology Classical
open Tempered HarmonicAnalysis.UnitConjugation

universe g v e f x o k

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) {θ : MulAut G}
    (A : TwistedExtension θ ρ)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem pullbackAction (a : G) (e : G ≃ₜ G) (f : SchwartzBruhat G)
    (hm : MeasurePreserving e μ μ) (he : ∀ x, e x = a * x * (θ a)⁻¹) (v : V) :
    integratedAction μ ρ hρ.1 (TestFunction.pullback e f) (A.op v) =
      ρ a⁻¹ (integratedAction μ ρ hρ.1 f (A.op (ρ a v))) := by
  have eq : (actionIntegrand ρ hρ.1 f (A.op (ρ a v))).comp e hm.measurable =
      (actionIntegrand ρ hρ.1 (TestFunction.pullback e f) (A.op v)).map (ρ a) := by
    ext x
    simp [he, A.intertwine, map_mul, Module.End.mul_apply]
  have h := AlgebraicIntegral.integral_comp_measurePreserving
    (actionIntegrand ρ hρ.1 f (A.op (ρ a v))) e hm
  rw [eq, AlgebraicIntegral.integral_linearMap _
    (actionIntegrand_finMeasSupp μ ρ hρ.1 (TestFunction.pullback e f) (A.op v)) (ρ a)] at h
  exact (ρ.inv_self_apply a _).symm.trans (congrArg (ρ a⁻¹) h)

/-- Twisted distribution characters kill twisted conjugation differences. -/
theorem twistedDifferences_le_ker :
    twistedDifferences μ θ ≤ LinearMap.ker (twistedDistribution μ ρ hρ A.op.toLinearMap) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, e, f, hm, he, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  let E : V ≃ₗ[ℂ] V :=
    { ρ a⁻¹ with
      invFun := ρ a
      left_inv := ρ.self_inv_apply a
      right_inv := ρ.inv_self_apply a }
  let T (b : SchwartzBruhat G) : finiteRankEnd V :=
    ⟨(Character.finiteRankIntegratedAction μ ρ hρ b).val.comp A.op.toLinearMap,
      (Character.finiteRankIntegratedAction μ ρ hρ b).property.comp_right _⟩
  have eq : T (TestFunction.pullback e f) = FiniteRankEnd.conjugate E (T f) := by
    apply Subtype.ext
    apply LinearMap.ext
    exact pullbackAction μ ρ hρ A a e f hm he
  exact (congrArg FiniteRankEnd.trace eq).trans (FiniteRankEnd.trace_conjugate E _)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [BorelSpace G] [μ.IsHaarMeasure] in
private theorem invariant_space (C : CompactType μ) (hC : C.Invariant θ)
    (v : V) (hv : v ∈ C.space ρ) : A.op v ∈ C.space ρ := by
  intro k
  obtain ⟨h, he, hη⟩ := hC k
  rw [← he, ← A.intertwine, hv h, map_smul, hη]

end

open GermDilation in
private theorem twistedLimit
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
    {β : LinearMap.BilinForm F X} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dX : AdditiveHaarMeasure X) {O : Type o} [Fintype O]
    {G : Type g} [TopologicalSpace G] (D : Distribution G)
    (B : CharacterGerm.{0,x,o,k} Unit X O) (S : SchwartzBruhat X → SchwartzBruhat G)
    (t : ℕ → Fˣ) (ht : Tendsto (fun m => (t m : F)) atTop (𝓝 0))
    (hr : ∀ r, SquareHomogeneous F (B.regular r) B.dim)
    (hl : ∀ j, SquareHomogeneous F (B.lower j) (B.lowerDim j))
    (hg : TwistedGerm B (pairingFourierSB ψ hs hn dX) S D) :
    (⟨fun m φ => S (regularDilation B.dim (t m) φ),
      fun r => (B.regular r).comp (pairingFourierSB ψ hs hn dX)⟩ :
      RegularChart G X O).HasLimit D (B.coeff ()) := by
  obtain ⟨U, hu, hU⟩ := hg
  intro φ
  let T := pairingFourierSB ψ hs hn dX
  have hlow : Tendsto (fun m => ∑ j, B.lowerCoeff () j *
      (dilationRadius (t m) ^ (B.dim - B.lowerDim j) * B.lower j (T φ))) atTop (𝓝 0) := by
    have h (j : B.K) : Tendsto (fun m => B.lowerCoeff () j *
        (dilationRadius (t m) ^ (B.dim - B.lowerDim j) * B.lower j (T φ))) atTop (𝓝 0) := by
      simpa only [zero_pow (Nat.sub_pos_of_lt (B.smaller j)).ne', zero_mul, mul_zero] using
        (((tendsToZero ht).pow (B.dim - B.lowerDim j)).mul_const
          (B.lower j (T φ))).const_mul (B.lowerCoeff () j)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => h j)
  have h := (tendsto_const_nhds (x := ∑ r, B.coeff () r * B.regular r (T φ))).add hlow
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [small ht B.dim φ hu] with m hm
  rw [hU _ hm]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [scaled ψ hs hn dX (hr r) le_rfl, Nat.sub_self, pow_zero, one_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [scaled ψ hs hn dX (hl j) (B.smaller j).le]

private theorem isolatedValue
    {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
    (θ : MulAut G) (C : ℕ → CompactType μ)
    {X : Type x} [TopologicalSpace X] [Zero X] {O : Type o} [Fintype O]
    (B : CharacterGerm.{0,x,o,k} Unit X O) (T : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat X)
    (S : SchwartzBruhat X → SchwartzBruhat G) (D : Distribution G) (r₀ : O) (d : ℝ)
    (hker : twistedDifferences μ θ ≤ LinearMap.ker D)
    (hg : TwistedGerm B T S D) (hi : IsolatesCompact B T S θ C r₀ d) :
    ∀ᶠ m in atTop, B.coeff () r₀ = (d : ℂ) * D (C m).f := by
  obtain ⟨U, hu, hU⟩ := hg
  filter_upwards [hi U hu] with m hm
  obtain ⟨φ, hφ, he, hr, ho, hl⟩ := hm
  have h := LinearMap.mem_ker.mp (hker he)
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, hU φ hφ,
    Finset.sum_eq_single r₀ (fun r _ hne => by rw [ho r hne, mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim), hr, mul_one] at h
  simpa only [hl, mul_zero, Finset.sum_const_zero, add_zero] using h

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option maxHeartbeats 500000 in
theorem twistedNorm : TwistedNormStatement.{v,e,f,x,o,k} := by
  intro p hp E
  let := E.canonicalNormedField
  let := E.canonicalValuativeRel
  let : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
  intro F _ _ _ _ _ σ hσ ψ n G
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro ν _ _ V _ _ ρ hadm hirr W C ψ₀ X _ _ _ _ _ _ _
    β hs hn dX O _ B S t r₀ d T D A ht hr hl hg ha hc hθ hd hi
  refine ⟨twistedLimit ψ₀ hs hn dX D B S t ht hr hl hg, ?_⟩
  rintro ⟨⟨Ω, hΩ⟩, s, hs', hW⟩
  have hnt : Nontrivial (glFunctionals ψ n ρ) :=
    ⟨Ω, 0, fun eq => hΩ (congrArg Subtype.val eq)⟩
  have htrace := compactTrace ν ρ hadm _ _ C W.op.toLinearMap s ha hc
    (fun ℓ ℓ' hℓ => (multiplicityOne p hp E n V ψ ρ hadm hirr ℓ ℓ' hℓ).exists) hW
    (hθ.mono fun m h => invariant_space ν ρ W (C m) h)
  have he := isolatedValue _ C B T S D r₀ d (twistedDifferences_le_ker ν ρ hadm W) hg hi
  obtain ⟨m, hm, hm'⟩ := (he.and htrace).exists
  change D (C m).f = if Nontrivial (glFunctionals ψ n ρ) then s else 0 at hm'
  rw [hm, hm', ite_eq_left hnt, norm_mul, hs', mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd]

end Langlands.Endoscopy.Generic
