import Langlands.Representation.RealReductive.IrreducibleGKInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.SmoothInvolutionProof
import Langlands.Representation.RealReductive.TwistedTraceFiniteLengthProof
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.LefschetzDensityKFiniteProof
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionReductionStatement
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Additivity and finite-length transfer of trace identities -/

namespace Langlands.RealReductive

open Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup MeasureTheory Filter
open scoped TensorProduct

set_option autoImplicit false

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]


section Trace
variable {V : HilbertRepresentation.{v, w} G} {H : Subgroup G} [MeasurableSpace H]
  [BorelSpace H] {μ : Measure H} {I : V.Space →L[ℂ] V.Space} {f g : G → ℂ} {a b : ℂ}

omit [IsTopologicalGroup G] in
theorem HasTwistedTraceOn.zero : HasTwistedTraceOn V.action H μ 0 I 0 := by
  refine ⟨0, isTraceClass_zero, operatorTrace_zero, fun x => ?_⟩
  simp

omit [IsTopologicalGroup G] in
theorem HasTwistedTraceOn.add (hf : HasTwistedTraceOn V.action H μ f I a)
    (hg : HasTwistedTraceOn V.action H μ g I b) : HasTwistedTraceOn V.action H μ (f + g) I (a + b) := by
  obtain ⟨A, hA, rfl, hAf⟩ := hf
  obtain ⟨B, hB, rfl, hBg⟩ := hg
  refine ⟨A + B, isTraceClass_add A B hA hB, operatorTrace_add A B hA hB, fun x => ?_⟩
  simp only [Pi.add_apply, add_smul, add_apply, (hAf x).2, (hBg x).2]
  exact ⟨(hAf x).1.add (hBg x).1, (integral_add (hAf x).1 (hBg x).1).symm⟩

omit [IsTopologicalGroup G] in
theorem HasTwistedTraceOn.unique (hf : HasTwistedTraceOn V.action H μ f I a)
    (hg : HasTwistedTraceOn V.action H μ f I b) : a = b := by
  obtain ⟨A, -, rfl, hA⟩ := hf
  obtain ⟨B, -, rfl, hB⟩ := hg
  exact congrArg operatorTrace (ContinuousLinearMap.ext fun x => (hA x).2.trans (hB x).2.symm)

end Trace

variable (R : RealReductiveGroup 𝔸 G) [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]

/-- Agreement of a whole-group test and a compact density on irreducible modules. -/
def IrreducibleTraceAgreement (θ : G →* G) (μ : Measure (⊤ : Subgroup G)) (φ d : G → ℂ) : Prop :=
  let M (V : HilbertRepresentation.{v, w} G) : GKModule.{u, v, w} R :=
    GKModule.ofRepresentation V.toFrechet (harishChandraKAction R _) (harishChandraLieAction R _)
      (isHarishChandraModuleOf_harishChandra R _)
  ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
    (M V).IsIrreducible → (M V).HasFiniteLength →
    ∀ (I : V.Space →L[ℂ] V.Space),
      ((∀ g x, I (V.action g x) = V.action (θ g) (I x)) ∧ Function.Involutive I) →
    ∀ IK : Module.End ℂ (harishChandraSpace R V.toFrechet), (∀ x, (IK x).val = I x.val) →
    ∃ c : ℂ, HasTwistedTraceOn V.action ⊤ μ φ I c ∧
      HasTwistedTraceOn V.action R.maximalCompact R.maximalCompactHaar d I c

omit [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] in
theorem biKFiniteTestFunctions_span (φ : R.biKFiniteTestFunctions) :
    (Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
      fun g : G => (φ : G → ℂ) ((p.1 : G) * g * (p.2 : G)))).FG := by
  obtain ⟨hTest, U, hU, hTranslate⟩ := φ.property
  let translates (p : R.maximalCompact × R.maximalCompact) (g : G) : ℂ :=
    (φ : G → ℂ) ((p.1 : G) * g * (p.2 : G))
  have hSpan : Submodule.span ℂ (Set.range translates) ≤ U :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hTranslate)
  let _ : FiniteDimensional ℂ U := Module.Finite.of_fg hU
  let _ := Submodule.finiteDimensional_of_le hSpan
  exact Module.Finite.iff_fg.mp inferInstance

set_option maxHeartbeats 600000 in
/-- Agreement with a Lefschetz density on irreducibles transfers its compact trace to
the whole-group test on all admissible finite-length modules. -/
theorem lefschetzTraceTransfer (θ : G →* G) (σ : R.SmoothKAutomorphism)
    (D : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (hσ : ∀ g, σ.toMulEquiv g = θ g)
    (hσ₂ : Function.Involutive σ.toMulEquiv) (hExp : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (F : HilbertRepresentation.{v, w₂} G) [FiniteDimensional ℂ F.Space]
    (θF : F.Space →L[ℂ] F.Space) (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
    (hL : ∀ X, L ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D X)
    (μ : Measure (⊤ : Subgroup G)) [μ.IsHaarMeasure] (φ : R.biKFiniteTestFunctions)
    (ha : IrreducibleTraceAgreement.{u,v,w} R θ μ φ (R.lefschetzDensity F θF L))
    (V : HilbertRepresentation.{v, w} G) (hAdm : IsAdmissibleLC V.action R.maximalCompact)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (hHC : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
    (hLength : (GKModule.ofRepresentation V.toFrechet ρ dπ hHC).HasFiniteLength)
    (I : V.Space →L[ℂ] V.Space) (hI : ∀ g, I ∘L V.action g = V.action (θ g) ∘L I)
    (hI₂ : I ∘L I = ContinuousLinearMap.id ℂ V.Space) (e : ℂ)
    (he : HasTwistedTraceOn V.action R.maximalCompact R.maximalCompactHaar
      (R.lefschetzDensity F θF L) I e) : HasTwistedTraceOn V.action ⊤ μ φ I e := by
  let density := R.lefschetzDensity F θF L
  have hDensity := lefschetzDensityKFinite R F θF L
  obtain ⟨hSmooth, hCompact⟩ := R.mem_smoothTestFunctions.mp φ.property.1
  have hFG := biKFiniteTestFunctions_span R φ
  let translates (p : R.maximalCompact × R.maximalCompact) (g : G) : ℂ :=
    (φ : G → ℂ) ((p.1 : G) * g * (p.2 : G))
  let restrict : (G → ℂ) →ₗ[ℂ] ((⊤ : Subgroup G) → ℂ) :=
    { toFun := fun f x => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφFG : (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      fun x : (⊤ : Subgroup G) => (φ : G → ℂ) ((k : G)⁻¹ * x))).FG := by
    have hle : Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
        fun x : (⊤ : Subgroup G) => (φ : G → ℂ) ((k : G)⁻¹ * x)) ≤
        (Submodule.span ℂ (Set.range translates)).map restrict := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      refine ⟨translates (k⁻¹, 1), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
      funext x
      simp [translates, restrict]
    let _ := Module.Finite.of_fg (hFG.map (f := restrict))
    let _ := Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp inferInstance
  have hDensityFG : (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      fun x : R.maximalCompact => density ((k : G)⁻¹ * x))).FG := by
    have hEq : (Set.range fun k : R.maximalCompact =>
        fun x : R.maximalCompact => density ((k : G)⁻¹ * x)) =
        Set.range (fun k : R.maximalCompact => fun x : R.maximalCompact =>
          density ((k : G) * x)) := by
      ext f
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k⁻¹, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k⁻¹, by simp⟩
    rw [hEq]
    exact hDensity.1.2
  let θK : R.maximalCompact →* R.maximalCompact :=
    (θ.comp R.maximalCompact.subtype).codRestrict R.maximalCompact fun k => by
      have hk : σ.toMulEquiv (k : G) ∈ R.maximalCompact.map σ.toMulEquiv.toMonoidHom :=
        ⟨k, k.property, rfl⟩
      rwa [σ.map_maximalCompact, hσ] at hk
  have hθ₂ : Function.Involutive θ := fun g => by
    rw [← hσ (θ g), ← hσ g]
    exact hσ₂ g
  have hθExp (X : R.lieAlgebra) : θ (R.exp X) = R.exp (D X) :=
    (hσ _).symm.trans (hExp X)
  let _ : CompactSpace R.maximalCompact := R.compactSpace_maximalCompact
  have hφCont : Continuous (φ : G → ℂ) := by
    let _ := moduleNormedRing 𝔸
    let _ := moduleNormedAlgebra 𝔸
    let _ := R.expChartedSpace
    exact hSmooth.continuous
  have hCompare := twistedTraceFiniteLength R θ θK D.toLinearMap L hθ₂ (fun _ => rfl)
    hθExp hL ⊤ R.maximalCompact le_top le_rfl
    μ R.maximalCompactHaar (φ : G → ℂ) density
    (hφCont.comp continuous_subtype_val)
    (hCompact.comp_isClosedEmbedding
      (show IsClosed ((⊤ : Subgroup G) : Set G) from isClosed_univ).isClosedEmbedding_subtypeVal)
    hφFG hDensity.1.1 (HasCompactSupport.of_compactSpace _) hDensityFG
  dsimp only at hCompare
  have hAll := hCompare ha
  have hCanonical := isHarishChandraModuleOf_harishChandra R V.toFrechet
  have hρ : ρ = harishChandraKAction R V.toFrechet := by
    ext k x
    exact (hHC.1 k x).trans (hCanonical.1 k x).symm
  have hdπ := hHC.lieAction_eq hCanonical
  have hLength' :
      (GKModule.ofRepresentation V.toFrechet (harishChandraKAction R V.toFrechet)
        (harishChandraLieAction R V.toFrechet) hCanonical).HasFiniteLength := by
    subst ρ
    subst dπ
    exact hLength
  obtain ⟨c, hφTrace, hc⟩ := hAll V hAdm hLength' I
    ⟨fun g x => DFunLike.congr_fun (hI g) x, fun x => DFunLike.congr_fun hI₂ x⟩
  exact (HasTwistedTraceOn.unique hc he) ▸ hφTrace

end Langlands.RealReductive
