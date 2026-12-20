import Langlands.Endoscopy.CoTempered.ClassicalDiagram
import Langlands.Endoscopy.CoTempered.UpperRectangleProof
import Langlands.Endoscopy.CoTempered.RawContinuationProof
import Langlands.Endoscopy.CoTempered.TraceGammaProof
import Langlands.Endoscopy.CoTempered.PairedExtensionProof
import Langlands.Endoscopy.CoTempered.PairedDescentProof
import Langlands.Endoscopy.CoTempered.DiagramSpecializationProof

/-! # Commutativity on the sorted induction and its marked standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open PairedExtension Langlands.Endoscopy.Classification

universe u g r i o t v k a w h j m n

/-- A lift from the marked occurrence detects both paths at zero. -/
private theorem exists_detecting_section {D : StarData.{u,g,r,i,o}} (M : StarMaps D)
    (hS : M.Specialization) : ∃ f, M.vertical f ≠ 0 ∧ M.vertical (M.top f) ≠ 0 := by
  have hirr : D.π.IsIrreducible :=
    (D.ambient.packet.label D.ambient.occ).val.exists_eq.choose_spec.choose
  rw [SmoothRep.IsIrreducible, Representation.irreducible_iff_isSimpleModule_asModule] at hirr
  let := IsSimpleModule.nontrivial (MonoidAlgebra ℂ D.G) D.π.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : D.π.representation.asModule)
  have hn : D.incl v ≠ 0 := fun h => hv (D.injective (h.trans (map_zero D.incl).symm))
  have hi : D.incl v ∈ Set.range (M.vertical ∘ M.into) := hS.1.symm ▸ Set.mem_range_self v
  obtain ⟨f, hf⟩ := hi
  change M.vertical (M.into f) = D.incl v at hf
  refine ⟨M.into f, hf.symm ▸ hn, ?_⟩
  have he : (if Even D.b then (1 : ℂ) else D.residualValue) ≠ 0 := by
    split
    · exact one_ne_zero
    · exact (AddChar.val_isUnit _ _).ne_zero
  rw [hS.2, map_smul, hf]
  exact smul_ne_zero he hn

set_option maxHeartbeats 2000000 in
/-- AGIKMS Theorem 6.5.1 for the given classical models. The scalar from
specialization also governs the restriction and the even-length case. -/
theorem classicalDiagram : ClassicalDiagramStatement.{u,g,r,i,o,t,v,k,a,w,h,j,m,n} := by
  intro V _ _ L G ψ hG B x p N d X _ _ K M hAt hS hs hd Y hy ψ₁ hB D y l hw
    A S hA hi F H J e T _ _ q₀ C s z ht hv hp hreg hU
    P Q w₂ U _ _ _ Z ν b hP hZ hZ' hmod P' L₀ N₀ O R M₀ _ _ P₀ w₀ I μ n₂ τ₂ hw₁ hw₀ hK
  -- Identify the paired map and obtain naturality in the zero fiber.
  have form : Formulas (L.transfer G.extension) p.residual X.ambient.group D y := by
    have he : X.ambient.group = B.group x := congrArg StarMember.group K.ambient
    rw [he]
    exact pairedExtension L G ψ hG p K.j K.one Y hy ψ₁ hB
  have hweight : weight B p.residual l ≠ 0 := by
    unfold l
    rw [hAt.inducing]
    exact hw
  obtain ⟨he, hinj, hpair⟩ := pairedDescent (L.transfer G.extension) p.residual X.ambient.group
    D y form K.inducingOcc hweight A S hA hi e q₀ C Z ν b hP hZ hZ' hmod
  have hp' : ∀ f, z (M.paired f) = e.paired (z f) := by
    intro f
    exact C.source.injective ((hp f).trans (hpair _).symm)
  -- Compare the two paths and the normalizers off the origin.
  obtain ⟨D₁⟩ := hU
  have hu := upperRectangle D₁.w₁ D₁.w₂ D₁.u X.factors.b D₁.e D₁.X F J D₁.commute
    D₁.imaginary D₁.regular D₁.restrict
  obtain ⟨D₂⟩ := hK
  have hr := @rawContinuation X.G _ _ _ _ _ _ P' L₀ N₀ O R D₂.closed
    D₂.meas D₂.borel D₂.measM D₂.borelM D₂.measR D₂.borelR D₂.μ D₂.haar D₂.ν D₂.ν₀
    D₂.lift D₂.same D₂.maximal D₂.refined F H D₂.raw J _ _ D₂.chamber D₂.regular D₂.scales
  obtain ⟨hf, hratio, _⟩ := traceGamma X.factors μ τ₂ R A.w w₀ I hw₁ hw₀ hd
  -- Transport the two nonvanishing tests to the source of the rectangle.
  obtain ⟨f, h₁, h₂⟩ := exists_detecting_section M hS
  have nv : (F 0).left.vertical (s f) ≠ 0 := by
    rw [← hv]
    exact fun h => h₁ (z.injective (h.trans (map_zero z).symm))
  have nt : (F 0).left.vertical (e.top (s f)) ≠ 0 := by
    rw [← ht, ← hv]
    exact fun h => h₂ (z.injective (h.trans (map_zero z).symm))
  obtain ⟨⟨c', hc', _, hcomm⟩, c, hc, cn, im, hsorted⟩ :=
    specialization F H J _ _ _ _ _ e hu hr hf hreg hinj ⟨_, nv⟩ ⟨_, nt⟩ he
  -- The unpaired and paired conclusions use the same extension value.
  have : c = c' := hc.unique hc'
  subst c'
  rw [hratio] at hc
  have full : ∀ v, M.paired (M.vertical v) = c • M.vertical (M.top v) := by
    intro v
    apply z.injective
    change z (M.paired (M.vertical v)) = z (c • M.vertical (M.top v))
    rw [hp', map_smul, hv, hv, ht]
    exact hcomm (s v)
  refine ⟨⟨c, hc, cn, full⟩, he, c, hc, cn, im, full, hsorted, fun v => ?_, fun hev v => ?_⟩
  · rw [full, hS.2, map_smul]
  · obtain ⟨w, rfl⟩ := hs hev v
    have ht' : M.top (M.into w) = M.into w := by rw [hS.2, ite_eq_left hev, one_smul]
    exact ⟨ht', by rw [full, ht']⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
