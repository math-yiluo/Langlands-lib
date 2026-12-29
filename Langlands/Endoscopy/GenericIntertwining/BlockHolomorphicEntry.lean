import Langlands.Endoscopy.GenericIntertwining.BlockRegularCorrection
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueProof

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining
universe u v
namespace LeviParabolic
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {s₀ : Λ}

/-- The single ordered entry of `SameLeviFamily.HolomorphicAt`. -/
def HolomorphicEntryAt (P Q : LeviParabolic M) (K : Subgroup G)
    (π : Λ → Representation ℂ M V)
    (J : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))) (s₀ : Λ) : Prop :=
  ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
    ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (h : Fin n → ∀ s, Q.toParabolic.sections (π s)),
      (∀ i, AnalyticAt ℂ (a i) s₀) ∧ (∀ i, Q.Flat K π (h i)) ∧
      ∀ᶠ s in 𝓝 s₀, J s (f s) = ∑ i, a i s • h i s

variable {J R : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}

theorem HolomorphicEntryAt.test (h : P.HolomorphicEntryAt Q K π J s₀)
    {f : ∀ s, P.toParabolic.sections (π s)} (hf : P.Flat K π f)
    (k : G) (hk : k ∈ K) (l : Module.Dual ℂ V) :
    AnalyticAt ℂ (fun s => l (Q.toParabolic.eval (π s) (J s (f s)) k)) s₀ := by
  obtain ⟨n, a, b, ha, hb, he⟩ := h f hf
  have hc : AnalyticAt ℂ (fun s => ∑ i, a i s * l (Q.toParabolic.eval (π s₀) (b i s₀) k)) s₀ :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i).mul analyticAt_const
  apply hc.congr
  filter_upwards [he] with s hs
  rw [hs, Parabolic.eval_sum_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, hb i s s₀ k hk]

theorem HolomorphicEntryAt.eq_of_frequently (h : P.HolomorphicEntryAt Q K π J s₀)
    (h' : P.HolomorphicEntryAt Q K π R s₀) (hP : P.HasFlatExtensions K π)
    (hQ : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (he : ∃ᶠ s in 𝓝 s₀, J s = R s) : J s₀ = R s₀ := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  obtain ⟨g, hg, rfl⟩ := hP s₀ f
  apply Q.sections_ext_of_eval_eq hQ
  intro k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique_of_frequently_eq (h.test hg k hk l).continuousAt
    (h'.test hg k hk l).continuousAt (he.mono fun s hs => by rw [hs])

end LeviParabolic

namespace BlockLine
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance holomorphicCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "sp" s => permutedParameter w s

theorem standard_extensions : (P₀).HasFlatExtensions K₀ τ := by
  intro t f
  let y := (source F B π t).symm f
  refine ⟨fun s => source F B π s (extendParameterEquiv π t s y), ?_, ?_⟩
  · intro s u k hk
    have he (a : Fin B.length → ℂ) : inducedEval (extendParameterEquiv π t a y) k = inducedEval y k :=
      congrFun (compactRestriction_extendParameterEquiv t a y) ⟨k,hk⟩
    rw [source_eval, source_eval, he, he]
  · have hy : extendParameterEquiv π t t y = y :=
      compactRestriction_injective t (compactRestriction_extendParameterEquiv t t y)
    exact (congrArg (source F B π t) hy).trans ((source F B π t).apply_symm_apply f)

/-- All block parameters vary simultaneously. -/
theorem holomorphic_commonEntry (A : Family.{u,v} w π) {a : (Fin B.length → ℂ) → ℂ}
    {s₀ : Fin B.length → ℂ} (ha : AnalyticAt ℂ a s₀) (hreg : A.IsRegularAt s₀) :
    (P₀).HolomorphicEntryAt Q₀ K₀ τ (fun s => a s • commonEntry A s) s₀ := by
  intro f hf
  let g (s : Fin B.length → ℂ) := (source F B π s).symm (f s)
  have hg (s : Fin B.length → ℂ) : compactRestriction (g s) = compactRestriction (g 0) := by
    have h (t : Fin B.length → ℂ) (k : K₀) : compactRestriction (g t) k =
        (standard F B).eval (τ t) (f t) k := by
      change inducedEval ((source F B π t).symm (f t)) k = _
      rw [← source_eval, Representation.Equiv.apply_symm_apply]
    funext k
    rw [h, h]
    exact hf s 0 _ k.property
  let e (s : Fin B.length → ℂ) := extendParameterEquiv π' 0 (sp s)
  let y (s : Fin B.length → ℂ) := (e s).symm (A.num s (g s))
  have hy : IsEntireFamily y := by
    obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
      (compactRestriction (π := π') (s := 0))
      (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
    convert (A.isEntireFamily_chartNumerator (compactRestriction (g 0))).map l using 1
    funext s
    have h : compactRestriction (y s) = A.chartNumerator (parameterPoint T₀ s)
        (compactRestriction (g 0)) := by
      rw [← hg s, ← A.chart]
      exact compactRestriction_extendParameterEquiv _ _ _
    exact (DFunLike.congr_fun hl (y s)).symm.trans (congrArg l h)
  obtain ⟨n, c, v, hc, hv⟩ := hy
  have hd : AnalyticAt ℂ (fun s => A.denAt s) s₀ := isEntire_regularEval T₀ A.den _ (Set.mem_univ _)
  refine ⟨n, fun i s => a s * ((A.denAt s)⁻¹ * c i s),
    fun i s => fromPermuted π w s (e s (v i)),
    fun i => ha.mul ((hd.inv hreg).mul (hc i _ (Set.mem_univ _))), ?_, ?_⟩
  · intro i s t k hk
    have hx : (weyl F B w).rep * k ∈ K₀ := (K₀).mul_mem
      (weylRepresentative_mem_maximalCompact T₀ B w) hk
    have he (u : Fin B.length → ℂ) : inducedEval (e u (v i)) ((weyl F B w).rep * k) =
        inducedEval (v i) ((weyl F B w).rep * k) :=
      congrFun (compactRestriction_extendParameterEquiv 0 (sp u) (v i)) ⟨_, hx⟩
    rw [fromPermuted_eval, fromPermuted_eval, he, he]
  · filter_upwards with s
    have he : A.num s (g s) = e s (y s) := ((e s).apply_symm_apply _).symm
    change a s • fromPermuted π w s ((A.denAt s)⁻¹ • A.num s (g s)) = _
    rw [he, hv, map_sum, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_smul (A.denAt s)⁻¹, smul_smul]

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
include hπ

theorem regularDirect_holomorphic : (P₀).HolomorphicEntryAt Q₀ K₀ τ X.regularDirect 0 :=
  holomorphic_commonEntry X.R (X.correction_analytic hπ) X.presentation.regular

/-- Any holomorphic continuation from an open set accumulating at zero gives the same
Whittaker-preserving value in the common-Levi target at the origin. -/
theorem value_of_open
    (J : ∀ s, ((standard F B).ind (τ s)).IntertwiningMap ((Q₀).toParabolic.ind (τ s)))
    (hJ : (P₀).HolomorphicEntryAt Q₀ K₀ τ J 0)
    {O : Set (Fin B.length → ℂ)} (ho : IsOpen O) (hd : (0 : Fin B.length → ℂ) ∈ closure O)
    (he : ∀ s ∈ O, J s = X.balancedDirect s) :
    J 0 = (forwardTransport F B w).entry (operator F B w π 0 X.jacquetValue) := by
  obtain ⟨U, _, du, eu⟩ := X.balancedDirect_dense
  have h : (0 : Fin B.length → ℂ) ∈ closure (O ∩ U) := by
    rw [mem_closure_iff]
    intro W hw h0
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp hd W hw h0
    obtain ⟨y, ⟨hy, hy'⟩, hy''⟩ := mem_closure_iff.mp (du x) (W ∩ O) (hw.inter ho) ⟨hx, hx'⟩
    exact ⟨y, hy, hy', hy''⟩
  rw [← X.regularDirect_zero]
  apply hJ.eq_of_frequently (X.regularDirect_holomorphic hπ) standard_extensions
    (target_height F B w).iwasawa
  exact (mem_closure_iff_frequently.mp h).mono fun s hs => (he s hs.1).trans (eu s hs.2)

/-- Identify a separately supplied normalized same-Levi value from its selected
entry, with inverse local coefficient as normalization divisor. -/
theorem value_of_sameLevi
    {S : Set (LeviParabolic (standard F B).M)} (hp : P₀ ∈ S) (hq : Q₀ ∈ S)
    {J : ∀ s, SameLeviFamily (standard F B).M (τ s)}
    {r : (Fin B.length → ℂ) → LeviParabolic (standard F B).M → LeviParabolic (standard F B).M → ℂ}
    {R : SameLeviFamily (standard F B).M (τ 0)}
    (hR : SameLeviFamily.IsNormalizedValue K₀ S τ J r 0 R)
    (hj : ∀ s, J s P₀ Q₀ = X.direct s)
    (hr : ∀ s, r s P₀ Q₀ = (X.gammaProduct s)⁻¹) :
    R P₀ Q₀ = (forwardTransport F B w).entry (operator F B w π 0 X.jacquetValue) := by
  obtain ⟨A, ha, he, U, hu, O, ho, _, hd, h⟩ := hR
  rw [← he _ hp _ hq]
  apply X.value_of_open hπ (fun s => A s P₀ Q₀) (ha _ hp _ hq) ho (hd (mem_of_mem_nhds hu))
  intro s hs
  rw [h s hs _ hp _ hq, hj, hr, inv_inv]
  rfl

end Operators
end BlockLine
end Langlands.Endoscopy.GenericIntertwining
