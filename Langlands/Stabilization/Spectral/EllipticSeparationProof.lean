import Langlands.Stabilization.Spectral.EllipticSeparation
import Langlands.Global.FiniteAdelicGroupCompactOpen
import Langlands.Global.AdelicIntertwiningNormalizedLevi

/-! # From elliptic rows to the proper sum and the selected trace -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u w z

/-- An adelic test function is fixed on the left by the image of a compact open
subgroup of the finite adelic points. -/
private theorem compactFixer {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {f : AdelicGroupPoints F G → ℂ} (ht : IsAdelicTestFunction F G f) :
    ∃ C : OpenSubgroup (FiniteAdelicGroupPoints F G),
      IsCompact (C : Set (FiniteAdelicGroupPoints F G)) ∧
      ∀ k ∈ C.toSubgroup.map (ofFinite F G).toMonoidHom, ∀ g, f (k * g) = f g := by
  obtain ⟨U, hU, hfix⟩ := ht.2.2
  let C := (⟨U, hU⟩ : OpenSubgroup _) ⊓ FiniteAdelicGroupPoints.compactOpenSubgroup F G
  refine ⟨C, (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G).of_isClosed_subset
    C.isClosed (fun _ hx => hx.2), ?_⟩
  rintro _ ⟨k, hk, rfl⟩ g
  exact hfix k hk.1 g

set_option maxHeartbeats 1600000 in
/-- For arbitrary proper terms, counted elliptic rows at every compact open level
give the trace-norm estimates for the main compression and for every proper
component of `piDisc`. -/
private theorem estimatesOfRows
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    (labels : Set (Label F G hsmooth))
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F)) (B : Datum hG A)
    {κ : Type w} [Fintype κ]
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
    [∀ l, Fintype (RegularClass (levi l))]
    {HP : κ → Type} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
    [∀ l, CompleteSpace (HP l)]
    {HQ : (Σ l, RegularClass (levi l)) → Type} [∀ i, NormedAddCommGroup (HQ i)]
    [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
      (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
    (S : Slice B)
    (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (hz : ∀ l x y, P.ρP l (B.lift x) y = y)
    (f : AdelicGroupPoints F G → ℂ) (isTest : IsAdelicTestFunction F G f)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hrows : ∀ C : OpenSubgroup (FiniteAdelicGroupPoints F G),
      IsCompact (C : Set (FiniteAdelicGroupPoints F G)) →
      let K := C.toSubgroup.map (ofFinite F G).toMonoidHom
      Nonempty (EllipticRows.{u,0,0,0} hsmooth B B.action (fun j : labels => mainSpace j.val L V B) K) ∧
        ∀ l, Nonempty (EllipticRows.{u,0,0,0} hsmooth B (P.ρP l)
          (fun j : labels => selectedSpan ((selected j.val L V B P).selected l)) K)) :
    TraceNormEstimate (fun (j : labels) p => mainOp j.val L V B hf p) ∧
    ∀ i, TraceNormEstimate (fun (j : labels) p => (piDisc j.val L V B P hf p).proper i) := by
  let v : CompactTest F G := ⟨f, isTest⟩
  obtain ⟨C, hC, hfix⟩ := compactFixer isTest
  have hcompact : IsCompact (C.toSubgroup.map (ofFinite F G).toMonoidHom :
      Set (AdelicGroupPoints F G)) := hC.image (ofFinite F G).continuous
  obtain ⟨⟨R₀⟩, hR₁⟩ := hrows C hC
  constructor
  · exact R₀.traceNormEstimate B.norm_action B.orbit B.U hcompact v hfix S (B.action_lift hθ)
  · intro i
    obtain ⟨R₁⟩ := hR₁ i.1
    exact R₁.traceNormEstimate (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
      (P.twistOp i) hcompact v hfix S (hz i.1)

set_option maxHeartbeats 1400000 in
/-- The trace-norm estimates for the realized proper terms `R.terms h s.val L V`
and a restricted tensor. -/
private theorem compressionBounds (H : SliceInputs.{u,w,z})
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (hL : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    (labels : Set (Label F G D.hsmooth)) (s : labels)
    (hrows : HasEllipticSelection R h labels s L V)
    (f : AdelicGroupPoints F G → ℂ) (htest : IsRestrictedTensor D.hsmooth L V f)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))) :
    let P := R.terms h s.val L V
    TraceNormEstimate (fun (j : labels) p => mainOp j.val L V B hf p) ∧
    ∀ i, TraceNormEstimate (fun (j : labels) p => (piDisc j.val L V B P hf p).proper i) := by
  intro P
  have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
    obtain ⟨e, he⟩ := R.geometric.1
    intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  have hz : ∀ l x y, P.ρP l (B.lift x) y = y := fun l x =>
    (H.induced (R.P l)).2 (R.source h l) _ (B.lift_mem x)
      (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
  have isTest : IsAdelicTestFunction F G f := by
    obtain ⟨a, b, ha, hb, he⟩ := htest
    rw [he]
    exact (H.regular H.translate H.level S s.val L hL V a b ha hb).2.1
  exact estimatesOfRows labels L V B P S hθ hz f isTest hf hrows

set_option maxHeartbeats 2200000 in
/-- At a level fixing the given test, the elliptic row estimates apply both
on the main space and on every induced space. Fed into the assumed
`ProperSliceSeparationStatement` and `FixedRadiusStatement`, these estimates
give the separation and the fixed-radius sum. -/
theorem ellipticSeparation : EllipticSeparationStatement.{u,w,z} := by
  intro H hsep hrad F _ _ G _ _ _ A _ _ _ _ _ D B κ R h S _ _ L hL V K hK pairs J f htest
    label labels s hrows P r
  have bounds (t : J) := compressionBounds H R h S L hL V labels s hrows (f t) (htest t)
  obtain ⟨he, hT, hW, hf, hs, hi, hsep'⟩ := hsep H R h S labels s L hL V f htest
    (fun t hf => (bounds t hf).1) (fun t hf => (bounds t hf).2)
  refine ⟨he, hT, hW, hf, hs, hi, ?_, hsep'⟩
  intro t
  exact (hrad D.hsmooth L V K hK pairs B P (hf t)).2
    (labelTraceBound_of_traceNorm labels L V B P (hf t) H.norms H.norms
      (bounds t (hf t)).1 (bounds t (hf t)).2)

end Langlands.Stabilization.Spectral
