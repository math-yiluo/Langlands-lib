import Langlands.Endoscopy.GenericIntertwining.BlockSignedReturn

noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining
universe u v

/-- A flat input on the new parameter space comes from a flat input on the
old parameter space by extending its value at the base point. -/
theorem LeviParabolic.HolomorphicEntryAt.comp_parameter
    {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ Ξ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    [NormedAddCommGroup Ξ] [NormedSpace ℂ Ξ]
    {π : Λ → Representation ℂ M V} {r : Ξ → Λ} {t : Ξ}
    {J : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    (h : P.HolomorphicEntryAt Q K π J (r t)) (hr : AnalyticAt ℂ r t)
    (hex : P.HasFlatExtensions K π) (hi : ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k) :
    P.HolomorphicEntryAt Q K (fun u => π (r u)) (fun u => J (r u)) t := by
  intro f hf
  obtain ⟨g, hg, ht⟩ := hex (r t) (f t)
  have he (u : Ξ) : f u = g (r u) := by
    apply P.sections_ext_of_eval_eq hi
    intro k hk
    exact (hf u t k hk).trans (by rw [hg (r u) (r t) k hk, ht])
  obtain ⟨n, a, b, ha, hb, hv⟩ := h g hg
  refine ⟨n, fun i u => a i (r u), fun i u => b i (r u), fun i => (ha i).comp hr,
    fun i u u' => hb i (r u) (r u'), ?_⟩
  filter_upwards [hr.continuousAt.eventually hv] with u hu
  rw [he]
  exact hu

namespace BlockLine
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis Whittaker
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance holReturnCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
local instance holReturnMeasure : MeasurableSpace F.Carrier := borel _
local instance holReturnBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance holReturnGroupMeasure (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance holReturnGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "τ'" => leviAction F A₀ π'
local notation "sp" s => permutedParameter w s
local notation "Q₁" => blockTarget F A₀ w⁻¹

theorem target_extensions : (Q₀).HasFlatExtensions K₀ τ := by
  intro t f
  obtain ⟨y, rfl⟩ := (fromPermuted_bijective π w t).2 f
  refine ⟨fun s => fromPermuted π w s (extendParameterEquiv π' (sp t) (sp s) y), ?_, ?_⟩
  · intro s u k hk
    have hx : (weyl F B w).rep * k ∈ K₀ := (K₀).mul_mem
      (weylRepresentative_mem_maximalCompact T₀ B w) hk
    have he (v : Fin B.length → ℂ) : inducedEval (extendParameterEquiv π' (sp t) (sp v) y)
        ((weyl F B w).rep * k) = inducedEval y ((weyl F B w).rep * k) :=
      congrFun (compactRestriction_extendParameterEquiv (sp t) (sp v) y) ⟨_, hx⟩
    rw [fromPermuted_eval, fromPermuted_eval, he, he]
  · exact congrArg (fromPermuted π w t) (compactRestriction_injective (sp t)
      (compactRestriction_extendParameterEquiv (sp t) (sp t) y))

theorem toPermuted_eval (s : Fin B.length → ℂ) (f : (Q₀).toParabolic.sections (τ s))
    (k : GeneralLinear N F.Carrier) :
    (standard F A₀).eval (τ' (sp s)) (toPermuted π w s f) k =
      tensorReindex π w ((Q₀).toParabolic.eval (τ s) f ((weyl F B w).rep⁻¹ * k)) := by
  let a := (forwardTransport F B w).conjugator.left (τ s)
  refine ((standard F A₀).map_eval (reindex F B w π s) (a f) k).trans ?_
  exact NormalizedIntertwining.Unnormalized.weylConjEmbeddedEquiv_apply F B w π s _

theorem toPermuted_flat {Λ : Type*} {r : Λ → Fin B.length → ℂ}
    {f : ∀ t, (Q₀).toParabolic.sections (τ (r t))} (hf : (Q₀).Flat K₀ (fun t => τ (r t)) f) :
    (standard F A₀).toLevi.Flat K₀ (fun t => τ' (sp (r t)))
      (fun t => toPermuted π w (r t) (f t)) := by
  intro s t k hk
  have hx : (weyl F B w).rep⁻¹ * k ∈ K₀ := (K₀).mul_mem
    ((K₀).inv_mem (weylRepresentative_mem_maximalCompact T₀ B w)) hk
  rw [toPermuted_eval, toPermuted_eval, hf s t _ hx]

variable (π w) in
/-- Change the return target into the original standard model. -/
def returnTarget (s : Fin B.length → ℂ) :
    ((Q₁).toParabolic.ind (τ' (sp s))).IntertwiningMap ((standard F B).ind (τ s)) :=
  (undoPermutation π s (inv_mul_cancel w)).comp (toPermuted π' w⁻¹ (sp s))

private theorem undo_flat {Λ : Type*} {r : Λ → Fin B.length → ℂ}
    {a : Equiv.Perm (Fin B.length)} (ha : a = 1)
    {f : ∀ t, (standard F (permutedShape B a)).sections
      (leviAction F (permutedShape B a) (permutedBlocks a π) (permutedParameter a (r t)))}
    (hf : (standard F (permutedShape B a)).toLevi.Flat K₀ (fun t =>
      leviAction F (permutedShape B a) (permutedBlocks a π) (permutedParameter a (r t))) f) :
    (P₀).Flat K₀ (fun t => τ (r t)) (fun t => undoPermutation π (r t) ha (f t)) := by
  subst a
  exact hf

theorem returnTarget_flat {Λ : Type*} {r : Λ → Fin B.length → ℂ}
    {f : ∀ t, (Q₁).toParabolic.sections (τ' (sp (r t)))}
    (hf : (Q₁).Flat K₀ (fun t => τ' (sp (r t))) f) :
    (P₀).Flat K₀ (fun t => τ (r t)) (fun t => returnTarget π w (r t) (f t)) :=
  undo_flat (π := π) (r := r) (inv_mul_cancel w)
    (toPermuted_flat (π := π') (w := w⁻¹) (r := fun t => sp (r t)) hf)

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
include hπ

theorem regularReturn_holomorphic :
    (Q₀).HolomorphicEntryAt P₀ K₀ τ (regularReturn π w Y) 0 := by
  have h := (Y.regularDirect_holomorphic (fun i => hπ (w⁻¹ i))).comp_parameter
    (r := permutedParameter w) (t := 0) ((permutedParameterCLM w).analyticAt 0)
    standard_extensions (standard_height F A₀).iwasawa
  intro f hf
  obtain ⟨n, a, b, ha, hb, he⟩ := h _ (toPermuted_flat (π := π) (w := w) (r := id) hf)
  refine ⟨n, a, fun i s => returnTarget π w s (b i s), ha,
    fun i => returnTarget_flat (π := π) (w := w) (r := id) (hb i), ?_⟩
  filter_upwards [he] with s hs
  exact (congrArg (returnTarget π w s) hs).trans (by rw [map_sum]; simp only [map_smul])

/-- Whittaker identities for the mutually inverse specializations. -/
theorem regular_whittaker
    {ω : Module.Dual ℂ (BlockTensor T₀ B π)} (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    {Ω Ω'} (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F A₀ π' ψ ν.val.measure (permutedDual π w ω) Ω') :
    (∀ f, (targetJacquet (ψ := ψ) π w Ω' 0).val (X.regularDirect 0 f) = (Ω 0).val f) ∧
    (∀ g, (Ω 0).val (regularReturn π w Y 0 g) = (targetJacquet (ψ := ψ) π w Ω' 0).val g) := by
  have h (f) : (targetJacquet (ψ := ψ) π w Ω' 0).val (X.regularDirect 0 f) = (Ω 0).val f := by
    change (Ω' (sp 0)).val (toPermuted π w 0 (X.regularDirect 0 f)) = _
    rw [toPermuted_regularDirect]
    exact (X.jacquetValue_preserves hπ hn hω hΩ hΩ' ((source F B π 0).symm f)).trans
      (congrArg (Ω 0).val ((source F B π 0).apply_symm_apply f))
  refine ⟨h, fun g => ?_⟩
  exact (h _).symm.trans (congrArg (targetJacquet (ψ := ψ) π w Ω' 0).val
    (X.regularReturn_right Y hπ g))

end Operators
end BlockLine
end Langlands.Endoscopy.GenericIntertwining
