import Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof
import Langlands.Representation.RealReductive.IrreducibleGKInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.LefschetzFunctionCenterFixedStatement
import Langlands.Representation.RealReductive.LefschetzScalarTestProof
import Langlands.Representation.RealReductive.SmoothInvolutionProof
import Langlands.Representation.RealReductive.TwistedTraceFiniteLengthProof
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # Proof of the Lefschetz function reduction for centre-fixed compact actions -/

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

set_option maxHeartbeats 600000 in
theorem lefschetzFunctionCenterFixed (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    LefschetzFunctionCenterFixedStatement.{u, v, w, w₂} R := by
  intro hCenter hForm hMultiplier hPrinciple s hs θ hθ L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
    μ hμ W hW
  let _ : FiniteDimensional ℂ F.Space := hFd
  let _ : μ.IsHaarMeasure := hμ
  obtain ⟨σ, D, hσ, hσ₂, hD, -, hExp, -, -, -⟩ := smoothInvolution R s hs θ hθ
  obtain ⟨B, hB, hBD⟩ := hForm s D.toLinearMap hD
  obtain ⟨N, Y, signs, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  have hDagger (a : Fin N) : R.dagger (Y a : 𝔸) = signs a • (Y a : 𝔸) := by
    rcases hY.adapted a with ⟨ha, hp⟩ | ⟨ha, hk⟩
    · simpa only [ha, one_smul] using R.mem_pSpace.mp hp
    · simpa only [ha, neg_smul, one_smul] using R.mem_realKAlgebra.mp hk
  have hSigns (a : Fin N) : signs a * signs a = 1 := by
    rcases hY.sign a with h | h <;> simp [h]
  have hAdapted := B.isAdaptedBasis_of_lieTraceForm hB hY.orthonormal hDagger hSigns
  have hΩ := R.casimir_mem_envelopingCenter hY.orthonormal hDagger hSigns
  have hσs (g : G) : R.toUnits (σ.toMulEquiv g) = (s.units (R.toUnits g))⁻¹ := by
    rw [hσ g, hθ g]
  obtain ⟨M, _, hM₁, -, -, -, -, -, hM₃, hM₄⟩ :=
    hMultiplier σ (Or.inr ⟨s, hs, hσs⟩) D.toLinearMap hExp B hBD Y signs hAdapted hΩ μ hμ
  obtain ⟨ε, hε, hTube⟩ := cartanTubeNeighborhood R B W hW
  have hr : 0 < ε / 2 := half_pos hε
  let density := R.lefschetzDensity F θF L
  have hDensity := lefschetzDensityKFinite R F θF L
  let a : R.kFiniteDistributionAlgebra := ⟨R.densityOperator density, hDensity.2⟩
  have hNormalize (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
      ∃ α : CasimirMultiplier, α.radius ≤ ε / 2 ∧
        α.transform (χ ⟨R.casimir Y signs, hΩ⟩) = 1 := by
    obtain ⟨α, ht, h1, -⟩ := hM₄ (χ ⟨R.casimir Y signs, hΩ⟩)
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    exact ⟨α j, le_of_lt hj, h1 j χ rfl⟩
  obtain ⟨α, hRadius, -, hTrace⟩ :=
    lefschetzScalarTest R Y signs hY hΩ μ F ρF dF hF θF L (fun β => M β a)
      (ε / 2) hr.le
      (fun V hAdm ρ dπ hHC χ hχ β T hT x y hy =>
        (hM₁ V hAdm ρ dπ hHC χ hχ β).1 a T hT x y hy)
      hNormalize
  let φ := M α a
  obtain ⟨hTest, U, hU, hTranslate⟩ := φ.property
  obtain ⟨hSmooth, hCompact⟩ := R.mem_smoothTestFunctions.mp hTest
  let translates (p : R.maximalCompact × R.maximalCompact) (g : G) : ℂ :=
    (φ : G → ℂ) ((p.1 : G) * g * (p.2 : G))
  have hSpan : Submodule.span ℂ (Set.range translates) ≤ U :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hTranslate)
  let _ : FiniteDimensional ℂ U := Module.Finite.of_fg hU
  let _ := Submodule.finiteDimensional_of_le hSpan
  have hFG : (Submodule.span ℂ (Set.range translates)).FG := Module.Finite.iff_fg.mp inferInstance
  have hSupport : tsupport (φ : G → ℂ) ⊆ W := by
    refine (hM₃ α a).trans (hTube α.radius ?_)
    rw [hRadius, abs_of_pos hr]
    exact half_lt_self hε
  refine ⟨φ, hSmooth, hCompact, hSupport, hFG, ?_⟩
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
    hθExp (fun X => hL X (D X) (hD X)) ⊤ R.maximalCompact le_top le_rfl
    μ R.maximalCompactHaar (φ : G → ℂ) density
    (hφCont.comp continuous_subtype_val)
    (hCompact.comp_isClosedEmbedding
      (show IsClosed ((⊤ : Subgroup G) : Set G) from isClosed_univ).isClosedEmbedding_subtypeVal)
    hφFG hDensity.1.1 (HasCompactSupport.of_compactSpace _) hDensityFG
  dsimp only at hCompare
  have hAll := hCompare (by
    intro V hAdm hIrr hLength I hTwist IK hIK
    let ρ := harishChandraKAction R V.toFrechet
    let dπ := harishChandraLieAction R V.toFrechet
    have hHC := isHarishChandraModuleOf_harishChandra R V.toFrechet
    obtain ⟨χ, hχ⟩ := irreducibleGKInfinitesimalCharacter R ρ dπ hHC.2.2
      (isAdmissibleGKModule_of_isHarishChandraModuleOf hAdm hHC) hIrr hCenter
    obtain ⟨e, he, hCompactTrace⟩ :=
      hPrinciple s hs θ hθ L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
        V hAdm ρ dπ hHC hLength I (fun g => ContinuousLinearMap.ext (hTwist.1 g))
        (ContinuousLinearMap.ext hTwist.2) IK hIK
    exact ⟨e, hTrace V hAdm ρ dπ hHC χ hχ I (TensorProduct.map IK θFK) e he hCompactTrace,
      hCompactTrace⟩)
  intro V hAdm ρ dπ hHC hLength I hI hI₂ IK hIK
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
  obtain ⟨e, he, heTrace⟩ :=
    hPrinciple s hs θ hθ L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
      V hAdm ρ dπ hHC hLength I hI hI₂ IK hIK
  obtain ⟨A, _, hA, hc⟩ := hc
  obtain ⟨B', _, hB', heTrace⟩ := heTrace
  have hAB : A = B' := ContinuousLinearMap.ext fun x => (hc x).2.trans (heTrace x).2.symm
  have hce : c = e := hA.symm.trans ((congrArg operatorTrace hAB).trans hB')
  exact ⟨e, he, hce ▸ hφTrace⟩

end Langlands.RealReductive
