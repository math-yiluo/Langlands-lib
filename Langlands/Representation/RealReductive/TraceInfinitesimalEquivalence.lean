import Langlands.Analysis.IsotypicBlockTrace
import Langlands.Representation.KFiniteDual
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-!
# Traces of infinitesimally equivalent admissible representations

For a linear real reductive group of inner type, two admissible Hilbert representations
whose Harish-Chandra modules are isomorphic have the same trace: if both integrated operators
`π(f)` (on any subgroup, against any measure) are trace class, their traces agree
(`hasTraceOn_eq_of_isEquivalent`).

The trace of `π(f)` is the sum of the traces of its blocks along the `K`-isotypic
decomposition of the Harish-Chandra module (`Langlands.Analysis.IsotypicBlockTrace`). Each block
is computed from matrix coefficients `x ↦ ℓ(π(x) v)` of `K`-finite vectors `v` against
functionals `ℓ` factoring through the projection onto one isotypic component. Since all
vectors of the Harish-Chandra module are `Z(𝔤_ℂ)`-finite (inner type and admissibility), such
a coefficient is determined by the `(𝔤_ℂ, K)`-module structure and its values on `K`
(`AnalyticMatrixCoefficientStatement`, part (b)), so the isomorphism of Harish-Chandra modules
matches the blocks of the two representations.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

section Blocks

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

omit [IsTopologicalGroup K] [CompactSpace K] in
/-- The projections onto the isotypic components of an admissible representation of a compact
group, in which every vector is finite with continuous coefficients, form a block family. -/
theorem isBlockFamily_proj (hfin : ∀ v : V, FiniteVectors.IsFiniteVector ρ v)
    (hcont : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (hadm : Archimedean.IsAdmissibleGKModule ρ)
    [IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule] :
    IsBlockFamily ρ fun c : KFiniteDual.Block ρ => KFiniteDual.proj c := by
  refine ⟨fun c v => KFiniteDual.proj_proj_self c v,
    fun i j hij v => KFiniteDual.proj_proj_of_ne i j (Ne.symm hij) v, fun c => ?_,
    fun c k v => KFiniteDual.proj_rho c k v, fun c N hN v hv => ?_, fun v => ?_⟩
  · have := KFiniteDual.finiteDimensional_block hfin hcont hadm c
    refine Submodule.finiteDimensional_of_le (S₂ := (KFiniteDual.blockSub c).toSubmodule) ?_
    rintro _ ⟨v, rfl⟩
    exact KFiniteDual.proj_mem c v
  · exact KFiniteDual.proj_mem_of_mem c ⟨N, fun k v hv => hN k v hv⟩ hv
  · obtain ⟨s, -, hs⟩ := KFiniteDual.exists_finset_proj (ρ := ρ) v
    exact ⟨s, hs.symm⟩

end Blocks

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The Harish-Chandra space of a Hilbert representation `V`, as a subspace of the Hilbert space
`V.Space` (with the linear structure of `V.Space`). -/
def hilbertHarishChandraSpace (R : RealReductiveGroup 𝔸 G) (V : HilbertRepresentation.{v, w} G) :
    Submodule ℂ V.Space where
  carrier := (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space)
  add_mem' ha hb := (harishChandraSpace R V.toFrechet).add_mem ha hb
  zero_mem' := (harishChandraSpace R V.toFrechet).zero_mem
  smul_mem' c _ hx := (harishChandraSpace R V.toFrechet).smul_mem c hx

/-- The identity of the Harish-Chandra space of `V.toFrechet` and
`hilbertHarishChandraSpace R V`. -/
def hilbertHarishChandraSpaceEquiv (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{v, w} G) :
    harishChandraSpace R V.toFrechet ≃ₗ[ℂ] hilbertHarishChandraSpace R V where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Let `R` be of inner type, `V` an admissible Hilbert representation and `W` a Hilbert
representation of `G`, and `e` a linear isomorphism between their Harish-Chandra modules
commuting with the actions of `K` and of `𝔤_ℂ`. If the integrated operators `V(f)` and `W(f)`
over a subgroup `H` are trace class with traces `a` and `b`, then `a = b`. -/
theorem hasTraceOn_eq_of_linearEquiv (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ)
    (V W : HilbertRepresentation.{v, w} G)
    (hVadm : IsAdmissibleLC V.action R.maximalCompact)
    (ρV : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hV : IsHarishChandraModuleOf R V.toFrechet ρV dV)
    (ρW : Representation ℂ R.maximalCompact (harishChandraSpace R W.toFrechet))
    (dW : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R W.toFrechet))
    (hW : IsHarishChandraModuleOf R W.toFrechet ρW dW)
    (e : harishChandraSpace R V.toFrechet ≃ₗ[ℂ] harishChandraSpace R W.toFrechet)
    (hK : ∀ k x, e (ρV k x) = ρW k (e x)) (hL : ∀ Z x, e (dV Z x) = dW Z (e x))
    {a b : ℂ} (ha : HasTraceOn V.action H μ f a) (hb : HasTraceOn W.action H μ f b) :
    a = b := by
  obtain ⟨TV, hTV, rfl, hTVint⟩ := ha
  obtain ⟨TW, hTW, rfl, hTWint⟩ := hb
  have : IsSemisimpleModule (MonoidAlgebra ℂ R.maximalCompact) ρV.asModule :=
    KFiniteDual.isSemisimpleModule hV.2.2.1 hV.2.2.2.1
  have hadmV : Archimedean.IsAdmissibleGKModule ρV :=
    isAdmissibleGKModule_of_submodule_of_isAdmissibleLC ρV hV.1 hVadm
  have hpV : IsBlockFamily ρV fun c : KFiniteDual.Block ρV => KFiniteDual.proj c :=
    isBlockFamily_proj hV.2.2.1 hV.2.2.2.1 hadmV
  let εV := hilbertHarishChandraSpaceEquiv R V
  let εW := hilbertHarishChandraSpaceEquiv R W
  let E := εV.symm.trans (e.trans εW)
  let ρV' : Representation ℂ R.maximalCompact (hilbertHarishChandraSpace R V) :=
    (εV.conjAlgEquiv ℂ).toMonoidHom.comp ρV
  let ρW' : Representation ℂ R.maximalCompact (hilbertHarishChandraSpace R W) :=
    (εW.conjAlgEquiv ℂ).toMonoidHom.comp ρW
  have hpV' := hpV.conj (ρ' := ρV') εV fun k v => rfl
  have hpW' := hpV.conj (ρ' := ρW') (e.trans εW) fun k v => congrArg εW (hK k v)
  obtain ⟨ℓV, hℓV, hsumV⟩ := exists_hasSum_blockTrace R.maximalCompactHaar
    (V.action.comp R.maximalCompact.subtype)
    (continuous_action_maximalCompact (R := R) (π := V.toFrechet))
    (hilbertHarishChandraSpace R V) (by exact dense_harishChandraSpace R V.toFrechet) ρV'
    (fun k m => hV.1 k (εV.symm m)) _ hpV' TV hTV
  obtain ⟨ℓW, hℓW, hsumW⟩ := exists_hasSum_blockTrace R.maximalCompactHaar
    (W.action.comp R.maximalCompact.subtype)
    (continuous_action_maximalCompact (R := R) (π := W.toFrechet))
    (hilbertHarishChandraSpace R W) (by exact dense_harishChandraSpace R W.toFrechet) ρW'
    (fun k m => hW.1 k (εW.symm m)) _ hpW' TW hTW
  -- Matrix coefficients of the Harish-Chandra module of `V` are matched with those of `W`.
  have hZ : ∀ w ∈ (⊤ : Submodule ℂ (harishChandraSpace R V.toFrechet)),
      IsEnvelopingCenterFinite R dV w := fun w _ =>
    isEnvelopingCenterFinite_of_admissible R hV.2.2 hadmV
      (fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z hz) w
  have hT : ∀ (ψ₁ : V.Space →L[ℂ] ℂ) (ψ₂ : W.Space →L[ℂ] ℂ),
      (∀ m : hilbertHarishChandraSpace R V, ψ₁ m = ψ₂ (E m)) →
      ∀ m : hilbertHarishChandraSpace R V, ψ₁ (TV m) = ψ₂ (TW (E m)) := by
    intro ψ₁ ψ₂ hkey m
    have hmc : ∀ (x : G) (w : harishChandraSpace R V.toFrechet),
        ψ₁ (V.toFrechet.action x (w : V.toFrechet.Space)) =
          ψ₂ (W.toFrechet.action x (e w : W.toFrechet.Space)) := by
      intro x w
      refine (analyticMatrixCoefficient 𝔸 G R V.toFrechet ρV dV hV).2 W.toFrechet ⊤
        e.toLinearMap ψ₁ ψ₂ hZ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun k w _ => ?_) (fun Y w _ => ?_) (fun k w _ => ?_) x w trivial
      · change ((e (ρV k w) : harishChandraSpace R W.toFrechet) : W.toFrechet.Space) = _
        rw [hK]
        exact hW.1 k (e w)
      · change ((e (dV ((1 : ℂ) ⊗ₜ[ℝ] Y) w) : harishChandraSpace R W.toFrechet) :
          W.toFrechet.Space) = _
        rw [hL]
        exact hW.2.1 Y (e w)
      · have h1 := hV.1 k w
        have h2 := hW.1 k (e w)
        change ψ₁ (V.toFrechet.action (k : G) (w : V.toFrechet.Space)) =
          ψ₂ (W.toFrechet.action (k : G) (e w : W.toFrechet.Space))
        rw [← h1, ← h2, ← hK]
        exact hkey (εV (ρV k w))
    rw [(hTVint (m : V.Space)).2,
      (hTWint ((E m : hilbertHarishChandraSpace R W) : W.Space)).2,
      ← ψ₁.integral_comp_comm (hTVint _).1, ← ψ₂.integral_comp_comm (hTWint _).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [map_smul, smul_eq_mul]
    exact congrArg (f (h : G) * ·) (hmc h (εV.symm m))
  refine hsumV.unique ?_
  convert hsumW using 1
  funext c
  have := hpV'.fin c
  have := hpW'.fin c
  refine trace_block_eq _ _ E (fun m => ?_) (ℓV c) (ℓW c) (hℓV c) (hℓW c) TV TW hT
  simp only [E, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]

/-- **Infinitesimally equivalent admissible representations have equal traces.** Let `R` be of
inner type, and `V`, `W` admissible Hilbert representations of `G` whose Harish-Chandra modules
are isomorphic as `(𝔤_ℂ, K)`-modules. If the integrated operators `V(f)` and `W(f)` over a
subgroup `H` are trace class with traces `a` and `b`, then `a = b`. Only the admissibility of
`V` is used. -/
theorem hasTraceOn_eq_of_isEquivalent (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ)
    (V W : HilbertRepresentation.{v, w} G)
    (hVadm : IsAdmissibleLC V.action R.maximalCompact)
    (ρV : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hV : IsHarishChandraModuleOf R V.toFrechet ρV dV)
    (ρW : Representation ℂ R.maximalCompact (harishChandraSpace R W.toFrechet))
    (dW : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R W.toFrechet))
    (hW : IsHarishChandraModuleOf R W.toFrechet ρW dW)
    (heq : (GKModule.ofRepresentation V.toFrechet ρV dV hV).IsEquivalent
      (GKModule.ofRepresentation W.toFrechet ρW dW hW))
    {a b : ℂ} (ha : HasTraceOn V.action H μ f a) (hb : HasTraceOn W.action H μ f b) :
    a = b := by
  obtain ⟨e, heK, heL⟩ := heq
  exact hasTraceOn_eq_of_linearEquiv R hR μ f V W hVadm ρV dV hV ρW dW hW e heK heL ha hb

end Langlands.RealReductive
