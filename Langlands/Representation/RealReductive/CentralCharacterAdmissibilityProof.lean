import Langlands.Representation.RealReductive.CentralCharacterAdmissibilityStatement
import Langlands.Representation.RealReductive.TracePowerCentralElements
import Langlands.Representation.RealReductive.SymbolInvariantIntegrality
import Langlands.Representation.IntegralInvariantsAdmissibility
import Langlands.Algebra.EnvelopingModuleSymbolVanishing
import Langlands.Algebra.EnvelopingModuleGradedEquivariance
import Langlands.Representation.SemisimpleFiltrationSplitting
import Langlands.Representation.RealReductive.TensoringCenterImage
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.Archimedean.RealGKSubmodule

/-! # Admissibility of finitely generated modules with an infinitesimal character -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping Langlands.Representation
  Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "𝕊" => SymmetricAlgebra ℂ R.complexLieAlgebra

private theorem pairAdjoint_eq_complexAdjoint' (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    R.pairAdjoint k x = R.complexAdjoint (k : G) x := by
  induction x using TensorProduct.inductionOn with
  | tmul z X => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

namespace GKModule

/-- A finitely generated `(𝔤_ℂ, K)`-module is generated over `U(𝔤_ℂ)` by a finite-dimensional
`K`-stable subspace: the span of the `K`-orbits of finitely many generators. -/
theorem exists_subrepresentation_generates (X : GKModule.{u, v, w} R)
    (hX : X.IsFinitelyGenerated) :
    ∃ W : Subrepresentation X.compactAction, FiniteDimensional ℂ W.toSubmodule ∧
      (letI : Module 𝔘 X.Space :=
        Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
       Submodule.span 𝔘 (W.toSubmodule : Set X.Space) = ⊤) := by
  let : Module 𝔘 X.Space :=
    Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
  have hfin : Module.Finite 𝔘 X.Space := hX
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := 𝔘) (M := X.Space)
  let ρ := X.compactAction
  let W : Subrepresentation ρ :=
    { toSubmodule := ⨆ i, FiniteVectors.orbitSpan ρ (f i)
      apply_mem_toSubmodule := fun g v hv => by
        refine Submodule.iSup_induction _ (motive := fun v =>
          ρ g v ∈ ⨆ i, FiniteVectors.orbitSpan ρ (f i)) hv (fun i v hv => ?_) ?_ (fun x y hx hy => ?_)
        · exact Submodule.mem_iSup_of_mem i
            ((FiniteVectors.orbitSubrepresentation ρ (f i)).apply_mem_toSubmodule g hv)
        · rw [map_zero]; exact zero_mem _
        · rw [map_add]; exact add_mem hx hy }
  refine ⟨W, ?_, ?_⟩
  · have : ∀ i, FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ (f i)) :=
      fun i => X.compatible.1 (f i)
    exact Submodule.finiteDimensional_iSup _
  · rw [eq_top_iff, ← hf, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span
      (Submodule.mem_iSup_of_mem i (FiniteVectors.self_mem_orbitSpan ρ (f i)))

/-- The Lie action of `𝔨 = R.kAlgebra` preserves every finite-dimensional `K`-stable subspace:
the action of `1 ⊗ Y`, `Y ∈ 𝔨₀`, is the derivative of the action of `exp (t Y)`. -/
theorem lieAction_mem_of_mem_kAlgebra (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction) {x : R.complexLieAlgebra} (hx : x ∈ R.kAlgebra)
    {v : X.Space} (hv : v ∈ W.toSubmodule) : X.lieAction x v ∈ W.toSubmodule := by
  have hx' : x ∈ R.kAlgebra.toSubmodule := hx
  rw [R.kAlgebra_toSubmodule_eq_span] at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    by_contra hnot
    obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hd := X.compatible.2.2.1 (R.maximalCompactOneParameter hY) _
      (R.isPairTangent_maximalCompactOneParameter hY) v ℓ
    have hzero : (fun t => ℓ (X.compactAction (R.maximalCompactOneParameter hY t) v)) =
        fun _ => 0 :=
      funext fun t => LinearMap.mem_ker.mp (hle (W.apply_mem_toSubmodule _ hv))
    rw [hzero] at hd
    exact hℓ (hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact W.toSubmodule.smul_mem c hx

end GKModule

/-- An element `f` of a commutative `ℂ`-algebra satisfying `fⁿ + ∑ cᵢ(z) fⁱ ↦ 0` under an
algebra map `Φ` killing every `z m` has integral image `Φ f`. -/
theorem isIntegral_of_monicRelation {A E : Type*} [CommRing A] [Algebra ℂ A] [Ring E]
    [Algebra ℂ E] (Φ : A →ₐ[ℂ] E) (z : ℕ → A) (hz : ∀ m, Φ (z m) = 0) (f : A) (n : ℕ)
    (c : Fin n → MvPolynomial ℕ ℂ)
    (h : Φ (f ^ n + ∑ i, MvPolynomial.aeval z (c i) * f ^ (i : ℕ)) = 0) :
    IsIntegral ℂ (Φ f) := by
  have hcoef : ∀ i, Φ (MvPolynomial.aeval z (c i)) =
      algebraMap ℂ E (MvPolynomial.constantCoeff (c i)) := by
    intro i
    induction c i using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, AlgHom.commutes, MvPolynomial.constantCoeff_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | mul_X p m hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, hz, mul_zero, map_mul,
        MvPolynomial.constantCoeff_X, mul_zero, map_zero]
  refine ⟨Polynomial.X ^ n + ∑ i : Fin n,
    Polynomial.C (MvPolynomial.constantCoeff (c i)) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  rw [← Polynomial.aeval_def]
  simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    hcoef] at h ⊢
  exact h

namespace GKModule

/-- The symmetric algebra action on the associated graded of `X` kills the ideal generated by
`𝔨`, for a `K`-stable generating subspace. -/
theorem kAlgebraIdeal_le_ker_moduleSymmetricAction (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction) :
    Ideal.span (SymmetricAlgebra.ι ℂ R.complexLieAlgebra ''
      (R.kAlgebra : Set R.complexLieAlgebra)) ≤
      RingHom.ker (moduleSymmetricAction (L := R.complexLieAlgebra)
        (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) W.toSubmodule) := by
  rw [Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  refine moduleSymmetricAction_ι_eq_zero_of_stable _ W.toSubmodule fun w hw => ?_
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact X.lieAction_mem_of_mem_kAlgebra W hx hw

/-- With infinitesimal character, the symbols `tr(Ω̂ᵐ)`, `m ≥ 1`, act by zero on the
associated graded. -/
theorem moduleSymmetricAction_symbolTracePower_eq_zero (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter R X.lieAction χ)
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : InfinitesimalBound.IsAdapted Y s) (m : ℕ) :
    moduleSymmetricAction (L := R.complexLieAlgebra)
      (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) W.toSubmodule
      (RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1)) = 0 := by
  let z : R.envelopingCenter :=
    ⟨RealReductiveGroup.tracePowerElement (Y : Fin N → R.lieAlgebra) s (m + 1),
      RealReductiveGroup.tracePowerElement_mem_envelopingCenter hY (m + 1)⟩
  refine moduleSymmetricAction_trace_pow_eq_zero _ W.toSubmodule
    (RealReductiveGroup.generatorTraceMatrix (Y : Fin N → R.lieAlgebra) s)
    (Nat.le_add_left 1 m) (χ z) ?_
  rw [← RealReductiveGroup.envelopingTraceMatrix_eq_map]
  exact hχ z

/-- `Ad(k)` on `U(𝔤_ℂ)` restricts on generators to `Ad(k)` on `𝔤_ℂ`. -/
theorem envelopingAdjoint_ι_eq_pairAdjoint (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    (R.envelopingAdjoint (k : G)).toAlgHom (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (R.pairAdjoint k x) := by
  change R.envelopingAdjoint (k : G) (UniversalEnvelopingAlgebra.ι ℂ x) = _
  rw [RealReductiveGroup.envelopingAdjoint_ι, pairAdjoint_eq_complexAdjoint']

/-- The associated graded `⊕ₙ Uₙ(𝔤_ℂ) W / Uₙ₋₁(𝔤_ℂ) W` of `X` for the filtration generated by
`W`, as a type with its additive group and complex vector space structures. -/
def gradedSpace (X : GKModule.{u, v, w} R) (W : Subrepresentation X.compactAction) : Type w :=
  FilteredModule.Graded (moduleFiltration R.complexLieAlgebra
    (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) W.toSubmodule)

noncomputable instance (X : GKModule.{u, v, w} R) (W : Subrepresentation X.compactAction) :
    AddCommGroup (X.gradedSpace W) :=
  inferInstanceAs (AddCommGroup (FilteredModule.Graded _))

noncomputable instance (X : GKModule.{u, v, w} R) (W : Subrepresentation X.compactAction) :
    Module ℂ (X.gradedSpace W) :=
  inferInstanceAs (Module ℂ (FilteredModule.Graded (moduleFiltration R.complexLieAlgebra
    (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) W.toSubmodule)))

/-- The action of `S(𝔤_ℂ)` on the associated graded. -/
noncomputable def gradedSymmetricAction (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction) : 𝕊 →ₐ[ℂ] Module.End ℂ (X.gradedSpace W) :=
  moduleSymmetricAction (L := R.complexLieAlgebra)
    (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) W.toSubmodule

/-- The action of `K` on the associated graded. -/
noncomputable def gradedAction (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction) :
    Representation ℂ R.maximalCompact (X.gradedSpace W) :=
  moduleGradedRepresentation (L := R.complexLieAlgebra)
    (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) X.compactAction W
    (fun k => (R.envelopingAdjoint (k : G)).toAlgHom) (fun k => R.pairAdjoint k)
    envelopingAdjoint_ι_eq_pairAdjoint
    (fun k a v => IsGKModule.envelopingAction_equivariant X.compatible k a v)

theorem gradedAction_symmetric (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction) (k : R.maximalCompact) (a : 𝕊)
    (v : X.gradedSpace W) :
    X.gradedAction W k (X.gradedSymmetricAction W a v) =
      X.gradedSymmetricAction W
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ R.complexLieAlgebra).comp
          (R.pairAdjoint k)) a) (X.gradedAction W k v) :=
  moduleGradedRepresentation_symmetric (L := R.complexLieAlgebra)
    (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) X.compactAction W
    (fun k => (R.envelopingAdjoint (k : G)).toAlgHom) (fun k => R.pairAdjoint k)
    envelopingAdjoint_ι_eq_pairAdjoint
    (fun k a v => IsGKModule.envelopingAction_equivariant X.compatible k a v) k a v

theorem finite_gradedSymmetricAction (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction) [FiniteDimensional ℂ W.toSubmodule] :
    letI : Module 𝕊 (X.gradedSpace W) :=
      Module.compHom _ (X.gradedSymmetricAction W).toRingHom
    Module.Finite 𝕊 (X.gradedSpace W) :=
  finite_moduleSymmetricModule (L := R.complexLieAlgebra) _ W.toSubmodule

/-- When `W` generates `X`, the action of `K` on `X` is equivalent to its action on the
associated graded. -/
noncomputable def gradedEquiv (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction)
    (hgen : letI : Module 𝔘 X.Space :=
        Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
      Submodule.span 𝔘 (W.toSubmodule : Set X.Space) = ⊤) :
    X.compactAction.Equiv (X.gradedAction W) := by
  let : CompactSpace R.maximalCompact :=
    isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : X.compactAction.IsSemisimpleRepresentation :=
    HasContinuousFiniteOrbits.isSemisimple ⟨X.compatible.1, X.compatible.2.1⟩
  exact FilteredModule.gradedEquiv (moduleFiltration R.complexLieAlgebra
      (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) W.toSubmodule) X.compactAction _
    (moduleFiltration_mono (L := R.complexLieAlgebra) _ W.toSubmodule)
    fun v => exists_mem_moduleFiltration (L := R.complexLieAlgebra) _ W.toSubmodule v hgen

theorem hasContinuousFiniteOrbits_gradedAction (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction)
    (hgen : letI : Module 𝔘 X.Space :=
        Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
      Submodule.span 𝔘 (W.toSubmodule : Set X.Space) = ⊤) :
    HasContinuousFiniteOrbits (X.gradedAction W) :=
  HasContinuousFiniteOrbits.of_equiv ⟨X.compatible.1, X.compatible.2.1⟩ (X.gradedEquiv W hgen)

theorem isAdmissible_of_gradedAction (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction)
    (hgen : letI : Module 𝔘 X.Space :=
        Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
      Submodule.span 𝔘 (W.toSubmodule : Set X.Space) = ⊤)
    (hadm : IsAdmissibleGKModule (X.gradedAction W)) : X.IsAdmissible :=
  hadm.of_injective (X.gradedEquiv W hgen).toIntertwiningMap
    (X.gradedEquiv W hgen).toLinearEquiv.injective

end GKModule

set_option maxHeartbeats 1000000 in
/-- **Admissibility from a monic relation of symbols.** Let `X` be finitely generated with
infinitesimal character `χ`. Suppose that every `K`-invariant `f ∈ S(𝔤_ℂ)` satisfies a monic
relation `fⁿ + ∑ cᵢ fⁱ ∈ (𝔨)` whose coefficients `cᵢ` are polynomials in the elements
`tr(Ω̂ᵐ)`, `m ≥ 1`, modulo the ideal generated by `𝔨`. Then `X` is admissible. -/
theorem isAdmissible_of_symbolRelation (X : GKModule.{u, v, w} R) (hX : X.IsFinitelyGenerated)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (hχ : HasSpecifiedInfinitesimalCharacter R X.lieAction χ)
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : InfinitesimalBound.IsAdapted Y s)
    (hrel : ∀ f : 𝕊, (∀ k : R.maximalCompact,
        SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ R.complexLieAlgebra).comp
          (R.pairAdjoint k)) f = f) →
      ∃ (n : ℕ) (c : Fin n → MvPolynomial ℕ ℂ),
        f ^ n + ∑ i, MvPolynomial.aeval
            (fun m => RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1))
            (c i) * f ^ (i : ℕ) ∈
          Ideal.span (SymmetricAlgebra.ι ℂ R.complexLieAlgebra ''
            (R.kAlgebra : Set R.complexLieAlgebra))) :
    X.IsAdmissible := by
  classical
  let : CompactSpace R.maximalCompact :=
    isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨W, hW, hgen⟩ := X.exists_subrepresentation_generates hX
  have hγ := X.hasContinuousFiniteOrbits_gradedAction W hgen
  have hτ : ∀ (v : R.complexLieAlgebra) (l : R.complexLieAlgebra →ₗ[ℂ] ℂ),
      Continuous fun k : R.maximalCompact => l (R.pairAdjoint k v) := by
    intro v l
    simp only [pairAdjoint_eq_complexAdjoint']
    exact (RealReductiveGroup.continuous_apply_complexAdjoint R l v).comp continuous_subtype_val
  have hker : Ideal.span (SymmetricAlgebra.ι ℂ R.complexLieAlgebra ''
      (R.kAlgebra : Set R.complexLieAlgebra)) ≤ RingHom.ker (X.gradedSymmetricAction W) :=
    X.kAlgebraIdeal_le_ker_moduleSymmetricAction W
  have hz : ∀ m, X.gradedSymmetricAction W
      (RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1)) = 0 :=
    X.moduleSymmetricAction_symbolTracePower_eq_zero W χ hχ hY
  have hadm : IsAdmissibleGKModule (X.gradedAction W) :=
    isAdmissibleGKModule_of_isIntegral_invariants R.pairAdjoint hτ (X.gradedSymmetricAction W)
      (X.finite_gradedSymmetricAction W) _ hγ (X.gradedAction_symmetric W) fun f hf => by
        obtain ⟨n, c, hmem⟩ := hrel f hf
        exact isIntegral_of_monicRelation (X.gradedSymmetricAction W) _ hz f n c
          (RingHom.mem_ker.mp (hker hmem))
  exact X.isAdmissible_of_gradedAction W hgen hadm

/-- **Harish-Chandra's admissibility theorem** (Wallach 1988, Corollary 3.4.7, printed p. 84):
a finitely generated `(𝔤_ℂ, K)`-module with an infinitesimal character is admissible. -/
theorem centralCharacterAdmissibility : CentralCharacterAdmissibilityStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R X hX χ hχ
  obtain ⟨N, Y, s, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  exact isAdmissible_of_symbolRelation X hX χ hχ hY fun f hf =>
    RealReductiveGroup.exists_symbolRelation hY f hf

end Langlands.RealReductive
