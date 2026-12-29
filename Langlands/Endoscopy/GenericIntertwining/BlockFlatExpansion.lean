import Langlands.Endoscopy.GenericIntertwining.BlockWhittakerAdjoint
import Langlands.Endoscopy.GenericIntertwining.LeviExpansion
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance expansionCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {w : Equiv.Perm (Fin B.length)} {r : ℂ → Fin B.length → ℂ}
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "sp" s => permutedParameter w s

variable (π w) in
/-- Put the permuted standard target in the common-Levi coordinates. -/
def fromPermuted (s : Fin B.length → ℂ) :
    induced T₀ A₀ π' (sp s) →ₗ[ℂ] (Q₀).toParabolic.sections (τ s) :=
  ((forwardTransport F B w).conjugator.left (τ s)).symm.toLinearEquiv.toLinearMap.comp
    (((standard F A₀).map (reindex F B w π s).symm).toLinearMap.comp
      (source F A₀ π' (sp s)).toLinearEquiv.toLinearMap)

theorem fromPermuted_eval (s : Fin B.length → ℂ) (f : induced T₀ A₀ π' (sp s))
    (g : GeneralLinear N F.Carrier) :
    (Q₀).toParabolic.eval (τ s) (fromPermuted π w s f) g =
      (PiTensorProduct.reindex ℂ (fun i => (π i : Type (max u v))) w).symm
        (inducedEval f ((weyl F B w).rep * g)) := by
  let x := source F A₀ π' (sp s) f
  let a := (standard F A₀).map (reindex F B w π s).symm x
  refine ((forwardTransport F B w).conjugator_left_symm_eval (τ s) a g).trans ?_
  refine ((standard F A₀).map_eval (reindex F B w π s).symm x _).trans ?_
  unfold x
  rw [source_eval]
  exact reindex_symm_apply F B w π s _

variable (r) in
theorem fromPermuted_flat (x : induced T₀ A₀ π' 0) :
    (Q₀).Flat K₀ (fun z => τ (r z)) (fun z => fromPermuted π w (r z)
      (extendParameterEquiv π' 0 (sp (r z)) x)) := by
  intro z t k hk
  have hx : (weyl F B w).rep * k ∈ K₀ := (K₀).mul_mem
    (weylRepresentative_mem_maximalCompact T₀ B w) hk
  have he (s : Fin B.length → ℂ) : inducedEval (extendParameterEquiv π' 0 (sp s) x)
      ((weyl F B w).rep * k) = inducedEval x ((weyl F B w).rep * k) :=
    congrFun (compactRestriction_extendParameterEquiv 0 (sp s) x) ⟨_, hx⟩
  rw [fromPermuted_eval, fromPermuted_eval, he, he]

/-- Evaluate a rational presentation in the two parabolics with the same Levi. -/
def commonEntry (A : Family.{u,v} w π) (s : Fin B.length → ℂ) :
    ((standard F B).ind (τ s)).IntertwiningMap ((Q₀).toParabolic.ind (τ s)) :=
  (forwardTransport F B w).entry (atParameter A s)

/-- Entire coefficients for the numerator give a single expansion even at
points where the denominator vanishes, with Lean's totalized inverse. -/
theorem commonEntry_expansion (A : Family.{u,v} w π) (hr : AnalyticOnNhd ℂ r Set.univ)
    (f : ∀ z, (standard F B).sections (τ (r z))) (hf : (P₀).Flat K₀ (fun z => τ (r z)) f) :
    ∃ (n : ℕ) (c : Fin n → ℂ → ℂ) (h : Fin n → ∀ z, (Q₀).toParabolic.sections (τ (r z))),
      (∀ i, AnalyticOnNhd ℂ (c i) Set.univ) ∧ (∀ i, (Q₀).Flat K₀ (fun z => τ (r z)) (h i)) ∧
      ∀ z, commonEntry A (r z) (f z) = ∑ i, ((A.denAt (r z))⁻¹ * c i z) • h i z := by
  let g (z : ℂ) := (source F B π (r z)).symm (f z)
  have hg : ∀ z, compactRestriction (g z) = compactRestriction (g 0) :=
    compactRestriction_source_symm.{u,v} (F := F) (B := B) (π := π) (r := r) (f := f)
      (fun z k hk => hf z 0 k hk)
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (compactRestriction (π := π') (s := 0))
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
  let e (z : ℂ) := extendParameterEquiv π' 0 (sp (r z))
  let H (s : Fin B.length → ℂ) := l (A.chartNumerator (parameterPoint T₀ s) (compactRestriction (g 0)))
  have hH : IsEntireFamily H := (A.isEntireFamily_chartNumerator (compactRestriction (g 0))).map l
  have he (z : ℂ) : A.num (r z) (g z) = e z (H (r z)) := by
    let y := (e z).symm (A.num (r z) (g z))
    have hy : compactRestriction y =
        A.chartNumerator (parameterPoint T₀ (r z)) (compactRestriction (g 0)) := by
      rw [← hg z, ← A.chart]
      exact compactRestriction_extendParameterEquiv _ _ _
    have hh : H (r z) = y := (congrArg l hy.symm).trans (DFunLike.congr_fun hl y)
    rw [hh, show y = (e z).symm (A.num (r z) (g z)) from rfl, LinearEquiv.apply_symm_apply]
  obtain ⟨n, c, v, hc, hv⟩ := hH
  refine ⟨n, fun i z => c i (r z), fun i z => fromPermuted π w (r z) (e z (v i)),
    fun i z hz => (hc i _ (Set.mem_univ _)).comp (hr z hz),
    fun i => fromPermuted_flat (π := π) (w := w) r (v i), ?_⟩
  intro z
  change fromPermuted π w (r z) ((A.denAt (r z))⁻¹ • A.num (r z) (g z)) = _
  rw [he, hv, map_sum, map_smul, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_smul]

theorem commonEntry_meromorphic (A : Family.{u,v} w π) (hr : AnalyticOnNhd ℂ r Set.univ)
    (hn : ∃ z, A.IsRegularAt (r z)) :
    (P₀).MeromorphicEntry Q₀ K₀ (fun z => τ (r z)) (fun z => commonEntry A (r z)) := by
  refine ⟨fun z => A.denAt (r z), fun z hz =>
    (isEntire_regularEval T₀ A.den _ (Set.mem_univ _)).comp (hr z hz), hn, ?_⟩
  intro f hf
  obtain ⟨n, c, h, hc, hh, he⟩ := commonEntry_expansion A hr f hf
  refine ⟨n, c, h, hc, hh, fun z hz => ?_⟩
  rw [he, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

end Langlands.Endoscopy.GenericIntertwining.BlockLine
