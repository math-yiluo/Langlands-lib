import Langlands.Covering.KazhdanPatterson.KPCoverPacketLinearStatement
import Langlands.Covering.KazhdanPatterson.KPCoverPacketWordsProof
import Langlands.Covering.KazhdanPatterson.KPArchWordExtensionProof
import Langlands.Covering.KazhdanPatterson.KPArchCorrelationSpanProof
import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionProof
import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationProof
import Langlands.Representation.Character.ProportionalSeparation

/-! # Linear covering packet traces from the genuine squared expansion -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open scoped Manifold ContDiff
open NormalizedTwoCocycle.Extension (projection)
set_option backward.isDefEq.respectTransparency false

open RankTwoMoments Langlands.TraceFormula.RestrictedTensor
open scoped Classical
open Filter
attribute [local irreducible] IsTraceClass leftModulus operatorTrace
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8192
open Langlands.Global.ArchimedeanGL
open scoped Matrix.Norms.Operator _root_.InnerProductSpace

/-- The outside packet and all the word identities work for arbitrary
archimedean tests with linear trace factors on the selected summands. -/
theorem kpCoverPacketLinear : KPCoverPacketLinearStatement := by
  intro K _ _ _ n _ hζ C Γ jArch ν hν hfin hne Y hY
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  obtain ⟨hcov, ht, hsc, -, hinv⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have hlc : LocallyCompactSpace Γ := hcov.locallyCompactSpace
  refine (kpCoverPacketWords K n hζ C ν hν hne Y hY).elim fun E h => h.elim fun e₁ h =>
    h.elim fun e₂ h => h.elim fun e₃ h => h.elim fun e₄ h => ?_
  have hLie := h.1
  refine h.2.elim fun V₀ hV₀ => ?_
  refine ⟨E,e₁,e₂,e₃,e₄,hLie,ht,hlc,hsc,V₀,?_⟩
  intro V hV W σ₀
  refine (hV₀ V hV).elim fun hv h => ?_
  refine ⟨hv,h.1,?_⟩
  intro G S tg htg t₂ sc ms bs μ hμ F ϖ q j hc U hU f π t common
  refine (h.2 μ).elim fun z hz => ?_
  refine ⟨z,hz.1,?_⟩
  intro Ω packet A hA ho hs
  refine (hz.2 Ω A hA ho hs).elim fun B hb => ?_
  refine ⟨B,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,?_⟩
  intro d hl B' R ρ σ U₀ ι τ G₀ D
  let : ∀ v, TopologicalSpace (G₀ v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G₀ v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G₀ v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G₀ v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G₀ v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion 2
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G₀ v) := fun _ => borel _
  have : ∀ v, BorelSpace (G₀ v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G₀ v) := fun v => localSplit_secondCountableTopology _ (D v)
  intro μ₀ _
  refine (hb.2.2.2.2 d hl D μ₀).elim fun hn h => h.elim fun hc₀ h => h.elim fun hσ hw => ?_
  refine ⟨hn,hc₀,hσ,?_⟩
  intro _ _ m _ Test Z M _ _ η ha hη coeff
  refine (hw m M η ha hη).elim fun p hp => ?_
  have : m.IsInvInvariant := hinv m
  let e := archimedeanGLCoordinates K 2
  let proj := kpPureArchimedeanProjection C.datum
  let Q := e.toMonoidHom.comp proj
  have hloc : IsLocalHomeomorph Q := (kpArchRegularApproximation K n hζ C).2.choose
  have hker : (Q.ker : Set Γ).Finite := by
    apply hcov.finite_ker.subset
    intro x hx
    exact MonoidHom.mem_ker.mpr (e.injective ((MonoidHom.mem_ker.mp hx).trans (map_one e).symm))
  have hspan := kpArchCorrelationSpan (E := E) Q hloc
    (e.surjective.comp hcov.surjective) hker m
  let FinTest := ∀ v, SchwartzBruhat (G₀ v)
  have hdet (i : A) : ∃ k, coeff k i ≠ 0 := by
    choose k hk using fun v => CharacterSeparation.exists_distribution_ne_zero
      (μ₀ v) (ha i v) (hη i v).2
    exact ⟨k, Finset.prod_ne_zero_iff.mpr fun v _ => hk v⟩
  let L := fun a => integratedManifoldTestAction 𝓘(ℝ, E) (σ a) (hσ a) m
  let Zl (a : ℝ) (k : FinTest) : Test →ₗ[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) := {
    toFun b := Z a b k
    map_add' b u := by
      simp only [Z,kpLabelExtension,map_add,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
    map_smul' c b := by
      simp only [Z,kpLabelExtension,map_smul,ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, RingHom.id_apply]
  }
  let J := fun l : List (W × ℕ × ℤ) =>
    kpDiscreteWordOperator (G := G) hν μ j hc U hU f (tameLetters l)
  have hu (a : ℝ) (g : Γ) (x y) : ⟪σ a g x, σ a g y⟫_ℂ = ⟪x,y⟫_ℂ :=
    kpLabelAction_inner hν C.ε.val B' d a g.val x y
  have hC (a : ℝ) (s : Test) : L a (kpManifoldCorrelation m s) = (L a s).adjoint ∘L L a s :=
    integrated_kpManifoldCorrelation m (σ a) (hσ a) (hu a) s
  have hZ (a : ℝ) (k : FinTest) (s : Test) :
      Zl a k (kpArchTestSquare m jArch C.ε.val s) = Zl a k (kpManifoldCorrelation m s) := by
    have hB : L a (kpArchTestSquare m jArch C.ε.val s) = (L a s).adjoint ∘L L a s :=
      (kpArchTestSquare_spec m jArch C.ε.val s).2.2 (σ a) (hσ a) (hu a)
        (kpLabelAction_inl hν C.ε.val B' d a)
    change Z a _ k = Z a _ k
    dsimp only [Z]
    unfold L at hB hC
    rw [hB, hC]
  refine (kpArchWordExtension m jArch C.ε.val hspan B W A FinTest (fun i => i.val) z (z Y)
    (fun i => d i.val) coeff hdet Zl J (tameScale q) hZ p hp.1 ?_).elim fun P hP => ?_
  · intro a k s
    dsimp only [Zl, LinearMap.coe_mk, AddHom.coe_mk, Z]
    unfold L at hC
    rw [hC]
    exact hp.2 a s k
  · refine ⟨P,?_,hP.2.1,fun a b k => hP.2.2 a k b⟩
    intro i
    have he : (fun s => P i (kpArchTestSquare m jArch C.ε.val s)) = p i :=
      funext fun s => (hP.1 i s).2
    rw [he]
    exact hp.1 i

end Langlands.KazhdanPatterson
