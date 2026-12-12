import Langlands.Representation.RealReductive.KFiniteDensityOperatorCalculus
import Langlands.Representation.RealReductive.IndexFunctionFromRegularizedMeasureProof
import Langlands.Representation.RealReductive.BiKFiniteTrace
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.RealReductive.SubgroupTraceTransport
import Langlands.Analysis.OperatorTraceProof

/-!
# Traces of operators that act on Harish-Chandra vectors through a density on `K`

For a Hilbert representation `π` of `G`, a density `h` on `K = R.maximalCompact` and a
compactly supported continuous `f` on `G`, suppose that `π(f) = ∫_G f(g) π(g) dμ(g)` acts on
every Harish-Chandra vector `x` by `π(f) x = t · π(h dk) x` for a scalar `t`, where `π(h dk) x`
is the value of the distribution `h dk` at `x` (`IsDistributionActionValue`). Then
`π(f) = t · π(h dk)`, so a trace `c` of `π(h dk)` gives the trace `t c` of `π(f)`
(`hasTraceOn_top_of_densityOperator`). This is how the clause (M1) of
`KFiniteMultiplierStatement` turns traces over `K` into traces over `G`.

The file also records, for an admissible Hilbert representation with irreducible
Harish-Chandra module `(ρ, dπ)`:

* every element of the centre of `U(𝔤_ℂ)` fixed by `Ad(G)` (for instance a Casimir element)
  acts by a scalar (`exists_lift_eq_algebraMap_of_isIrreducible`), and in inner type the whole
  centre does, so `dπ` has an infinitesimal character
  (`exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible`);
* the Harish-Chandra module has finite length (`GKModule.hasFiniteLength_of_isIrreducible`).
-/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Linearity of integrated operators and traces in the function -/

section Linear

variable {G' : Type*} [Group G'] [TopologicalSpace G']
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : G' →* (E →L[ℂ] E)} {H : Subgroup G'} [MeasurableSpace H] [BorelSpace H] {μ : Measure H}

theorem HasIntegratedOperator.add {f f' : G' → ℂ} {T T' : E →L[ℂ] E}
    (hT : HasIntegratedOperator π H μ f T) (hT' : HasIntegratedOperator π H μ f' T') :
    HasIntegratedOperator π H μ (f + f') (T + T') := fun x => by
  obtain ⟨hi, hx⟩ := hT x
  obtain ⟨hi', hx'⟩ := hT' x
  refine ⟨?_, ?_⟩
  · convert hi.add hi' using 1
    funext h
    simp only [Pi.add_apply, add_smul]
  · simp only [Pi.add_apply, add_smul, add_apply]
    rw [integral_add hi hi', hx, hx']

theorem HasIntegratedOperator.const_smul {f : G' → ℂ} {T : E →L[ℂ] E} (a : ℂ)
    (hT : HasIntegratedOperator π H μ f T) :
    HasIntegratedOperator π H μ (a • f) (a • T) := fun x => by
  obtain ⟨hi, hx⟩ := hT x
  refine ⟨?_, ?_⟩
  · convert hi.smul a using 1
    funext h
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_apply]
    rw [integral_smul, hx]

theorem HasTraceOn.const_smul {f : G' → ℂ} {c : ℂ} (a : ℂ) (hc : HasTraceOn π H μ f c) :
    HasTraceOn π H μ (a • f) (a * c) := by
  obtain ⟨T, hT, rfl, hTi⟩ := hc
  exact ⟨a • T, isTraceClass_smul a T hT, operatorTrace_smul a T hT, hTi.const_smul a⟩

theorem HasTraceOn.sum {ι : Type*} (s : Finset ι) {f : ι → G' → ℂ} {c : ι → ℂ}
    (hc : ∀ i ∈ s, HasTraceOn π H μ (f i) (c i)) :
    HasTraceOn π H μ (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (hasTraceOn_zero (π := π) (H := H) (μ := μ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa only [Pi.add_def] using (hc i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

end Linear

/-! ### Densities on `K` in the algebra of `K`-finite distributions -/

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The operator of a `K`-finite density `h dk` lies in the algebra of `K`-finite
distributions: it is the generator for the identity of `G` and `u = 1`. -/
theorem densityOperator_mem_kFiniteDistributionAlgebra {h : G → ℂ} (hh : R.IsKFiniteDensity h) :
    R.densityOperator h ∈ R.kFiniteDistributionAlgebra := by
  refine NonUnitalAlgebra.subset_adjoin (R := ℂ) ⟨SmoothKAutomorphism.refl, 1, h, hh, ?_⟩
  rw [map_one, one_mul, SmoothKAutomorphism.transport_refl]

end RealReductiveGroup

/-! ### From traces over `K` to traces over `G` -/

/-- **Traces through a density on `K`.** Let `f` be continuous with compact support on `G` and
`h` continuous on `K`. If the operator `π(f) = ∫_G f(g) π(g) dμ(g)` maps every Harish-Chandra
vector `x` to `t • y` whenever `y` is the value of `h dk` at `x`, and `π(h dk)` is trace class
with trace `c`, then `π(f)` is trace class with trace `t * c`. -/
theorem hasTraceOn_top_of_densityOperator (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{v, w} G) [MeasurableSpace (⊤ : Subgroup G)]
    [BorelSpace (⊤ : Subgroup G)] (μ : Measure (⊤ : Subgroup G)) [IsFiniteMeasureOnCompacts μ]
    {f : G → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) {h : G → ℂ}
    (hh : Continuous fun k : R.maximalCompact => h k) (t : ℂ)
    (hM : ∀ T : V.Space →L[ℂ] V.Space, HasIntegratedOperator V.action ⊤ μ f T →
      ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
        R.IsDistributionActionValue V.action (R.densityOperator h) (x : V.toFrechet.Space) y →
          T (x : V.toFrechet.Space) = t • y)
    {c : ℂ} (hc : HasTraceOn V.action R.maximalCompact R.maximalCompactHaar h c) :
    HasTraceOn V.action ⊤ μ f (t * c) := by
  obtain ⟨S, hS, rfl, hSint⟩ := hc
  obtain ⟨hf', hfc'⟩ := continuous_hasCompactSupport_top hf hfc
  obtain ⟨T, hT⟩ := exists_hasIntegratedOperator V.action V.continuous_action ⊤ μ hf' hfc'
  have heq : Set.EqOn (T : V.Space → V.Space) (t • S : V.Space →L[ℂ] V.Space)
      (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space) := fun x hx =>
    hM T hT ⟨x, hx⟩ (S x) (R.isDistributionActionValue_densityOperator V.action hh hSint x)
  have hTS : T = t • S :=
    DFunLike.coe_injective (Continuous.ext_on (dense_harishChandraSpace R V.toFrechet)
      T.continuous (t • S).continuous heq)
  refine ⟨T, ?_, ?_, hT⟩
  · rw [hTS]
    exact isTraceClass_smul t S hS
  · rw [hTS]
    exact operatorTrace_smul t S hS

/-! ### Irreducible Harish-Chandra modules -/

section Irreducible

variable (R : RealReductiveGroup 𝔸 G)

open Matrix in
/-- If `π` is admissible for `K` and `ρ` is the restriction of `π` to the Harish-Chandra
vectors, then `ρ` is admissible as a `K`-module: each space of `K`-intertwiners from a
continuous finite-dimensional representation of `K` into `ρ` embeds in the corresponding space
for `π`. -/
theorem isAdmissibleGKModule_of_harishChandraSpace (π : FrechetRepresentation.{v, w} G)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
    (hρ : ∀ (k : R.maximalCompact) (x : harishChandraSpace R π),
      (ρ k x : π.Space) = π.action (k : G) x)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) : IsAdmissibleGKModule ρ := by
  intro d τ hτ
  let ρ₀ := π.linearRepresentation.comp R.maximalCompact.subtype
  let P := gkIntertwiners ρ d τ
  let Q := gkIntertwiners ρ₀ d τ
  have : FiniteDimensional ℂ Q := hadm d τ hτ
  let j : P →ₗ[ℂ] Q :=
    LinearMap.codRestrict Q
      ((LinearMap.llcomp ℂ _ _ _ (harishChandraSpace R π).subtype).comp P.subtype) fun f => by
      intro k x
      change (f.val (τ k *ᵥ x) : π.Space) = π.action (k : G) (f.val x)
      rw [f.prop k x, hρ]
  refine FiniteDimensional.of_injective j fun f g h => ?_
  exact Subtype.ext (LinearMap.ext fun x =>
    Subtype.val_injective (congrArg (fun q : Q => q.val x) h))

/-- The adjoint action of `K` in the Harish-Chandra pair is the restriction of the complexified
adjoint action of `G`. -/
theorem pairAdjoint_eq_complexAdjoint' (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    R.pairAdjoint k x = R.complexAdjoint (k : G) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a X =>
    rw [R.pairAdjoint_tmul, R.complexAdjoint_tmul]
    congr 1
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The compact group acts on the enveloping action through `Ad`. -/
theorem compact_mul_lift_eq {π : FrechetRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (h : IsHarishChandraModuleOf R π ρ dπ) (k : R.maximalCompact)
    (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
    ρ k * UniversalEnvelopingAlgebra.lift ℂ dπ z =
      UniversalEnvelopingAlgebra.lift ℂ dπ (R.envelopingAdjoint (k : G) z) * ρ k := by
  obtain ⟨_, _, _, _, _, hcov⟩ := h
  induction z using InfinitesimalCharacter.envInduction with
  | algebraMap c =>
    simp only [AlgEquiv.commutes, AlgHom.commutes]
    exact (Algebra.commutes c (ρ k)).symm
  | ι x =>
    rw [R.envelopingAdjoint_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    refine LinearMap.ext fun y => ?_
    simpa only [Module.End.mul_apply, R.harishChandraPair_ad, pairAdjoint_eq_complexAdjoint' R]
      using hcov k x y
  | mul a b ha hb =>
    simp only [map_mul]
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, ha, hb]

/-- **Schur's lemma for central elements.** On the irreducible Harish-Chandra module of an
admissible representation, every element of the centre of `U(𝔤_ℂ)` fixed by `Ad(G)` (such as
a Casimir element) acts by a scalar. -/
theorem exists_lift_eq_algebraMap_of_isIrreducible {π : FrechetRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (h : IsHarishChandraModuleOf R π ρ dπ)
    (hirr : IsIrreducibleGKModule ρ dπ) (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (hc : z ∈ R.envelopingCenter)
    (hfix : ∀ g : G, R.envelopingAdjoint g z = z) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ dπ z =
      algebraMap ℂ (Module.End ℂ (harishChandraSpace R π)) c := by
  have ⟨hρ, _, hfin, hcont, _, _⟩ := h
  refine hirr.exists_eq_algebraMap_of_commute
    (isAdmissibleGKModule_of_harishChandraSpace R π ρ hρ hadm)
    hfin hcont (UniversalEnvelopingAlgebra.lift ℂ dπ z) (fun k => ?_) (fun X => ?_)
  · show UniversalEnvelopingAlgebra.lift ℂ dπ z * ρ k = ρ k * UniversalEnvelopingAlgebra.lift ℂ dπ z
    rw [compact_mul_lift_eq R h k z, hfix]
  · apply Commute.symm
    change dπ X * UniversalEnvelopingAlgebra.lift ℂ dπ z = UniversalEnvelopingAlgebra.lift ℂ dπ z * dπ X
    have hX := congrArg (UniversalEnvelopingAlgebra.lift ℂ dπ)
      ((Subalgebra.mem_center_iff.mp hc) (UniversalEnvelopingAlgebra.ι ℂ X))
    simpa only [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using hX

/-- **Infinitesimal characters of irreducible modules in inner type.** For `G` of inner type,
the irreducible Harish-Chandra module of an admissible representation has an infinitesimal
character: the centre of `U(𝔤_ℂ)` acts through an algebra character `χ`. -/
theorem exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible (hR : R.IsInnerType)
    {π : FrechetRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (h : IsHarishChandraModuleOf R π ρ dπ)
    (hirr : IsIrreducibleGKModule ρ dπ) (hadm : IsAdmissibleLC π.action R.maximalCompact) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dπ χ :=
  exists_hasSpecifiedInfinitesimalCharacter R dπ fun z hz =>
    exists_lift_eq_algebraMap_of_isIrreducible R h hirr hadm z hz fun g =>
      innerTypeEnvelopingCenter 𝔸 G R hR g z hz

end Irreducible

namespace GKModule

variable {R : RealReductiveGroup 𝔸 G}

/-- An irreducible `(𝔤_ℂ, K)`-module has finite length: its only jointly stable subspaces are
`0` and the whole space. -/
theorem hasFiniteLength_of_isIrreducible {X : GKModule.{u, v, w} R} (hX : X.IsIrreducible) :
    X.HasFiniteLength := by
  have : Finite (GKStableSubspaces X.compactAction X.lieAction) := by
    refine Finite.of_surjective (fun b : Bool =>
      if b then (⊤ : GKStableSubspaces X.compactAction X.lieAction) else ⊥) fun a => ?_
    rcases hX.2 a.val a.prop.1 a.prop.2 with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩
  exact ⟨Finite.to_wellFoundedLT, Finite.to_wellFoundedGT⟩

end GKModule

end Langlands.RealReductive
