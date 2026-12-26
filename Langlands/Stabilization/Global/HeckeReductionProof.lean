import Langlands.Stabilization.Global.HeckeReduction

/-! # Proof of the preliminary comparison on a simple group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u v w i

variable {F : Type} [Field F] [NumberField F]

namespace HeckeSpectrum

/-- Level expansions of two linear forms subtract to a level expansion of
their difference. -/
theorem ExpandsAt.sub {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {U : HeckeSpectrum F G} {D : HeckeData F G} {V : Finset (FinitePlace F)}
    {I L : D.space →ₗ[ℂ] ℂ} {P Q : U.LevelParts D}
    (hP : ExpandsAt V I P) (hQ : ExpandsAt V L Q) : ExpandsAt V (I - L) (P - Q) where
  good := hP.good
  total S hS f := by
    rw [Pi.sub_apply, LinearMap.sub_apply, Finsupp.sum_sub_index (fun _ _ _ => rfl),
      hP.total S hS f, hQ.total S hS f, LinearMap.sub_apply]
  bound S hS b := by
    obtain ⟨C₁, h₁⟩ := hP.bound S hS b
    obtain ⟨C₂, h₂⟩ := hQ.bound S hS b
    refine ⟨C₁ ∪ C₂, fun f hf => ?_⟩
    rw [Pi.sub_apply, LinearMap.sub_apply]
    exact Finsupp.support_sub.trans (Finset.union_subset_union (h₁ f hf) (h₂ f hf))
  eigen S hS f h := by
    obtain ⟨g₁, hg₁, e₁⟩ := hP.eigen S hS f h
    obtain ⟨g₂, hg₂, e₂⟩ := hQ.eigen S hS f h
    obtain rfl : g₂ = g₁ := Subtype.ext (hg₂.trans hg₁.symm)
    refine ⟨g₂, hg₁, fun c => ?_⟩
    simp only [Pi.sub_apply, LinearMap.sub_apply, Finsupp.sub_apply, e₁, e₂, mul_sub]

end HeckeSpectrum

/-- A component is the coefficient at `c` after regrouping by `q`. -/
theorem HeckeStage.component_eq_mapDomain {X : HeckeStage F} {Q : Type*}
    (q : ↥(X.U.CA X.D) → Q) (A : X.U.ClassParts X.D) (c : Q) (f : X.D.space) :
    X.component q A c f = Finsupp.mapDomain q (A f) c := rfl

/-- Arthur's (3.4.8)–(3.4.9) at a label outside the simultaneous parameter image. -/
theorem heckeReduction : HeckeReductionStatement.{u,v,w,i} := by
  intro hb hi hl hd ht hs hfr hj ho hdis hsp F _ _ K _ _ _ A N G R t O
  -- The level expansion of the difference of the two terms.
  have hUW : ExpandsAt G.X.V (O.I - O.L) (O.U - O.W) := O.trace.sub O.stable.level
  obtain ⟨-, P, C, hP, hC, -, -, hq⟩ := hs hl hd ht O.B O.admissible
    (fun S hS h f => by
      obtain ⟨g, hg, -⟩ := O.trace.eigen S hS f h
      exact ⟨g, hg⟩)
    (O.I - O.L) O.L' O.U' O.C' O.total O.expansions
  -- Uniqueness of level expansions identifies the two level families.
  have hPU : ∀ S, G.X.V ⊆ S → P S = (O.U - O.W) S := fun S hS =>
    (hd hl G.X.U G.X.D G.X.levels G.X.V (O.I - O.L) P hP).2.1 G.X.V (O.U - O.W) hUW S hS hS
  have hCI : ∀ S, G.X.V ⊆ S → ∀ f : G.X.Level S,
      C (includeLevel f) = (G.invariant t - G.stable t) (includeLevel f) := by
    intro S hS f
    rw [← hC.group S hS f, hPU S hS]
    simp only [Pi.sub_apply, LinearMap.sub_apply, Finsupp.mapDomain_sub]
    rw [O.classes.group S hS f, O.stable.global.group S hS f]
  have classes : O.B.ClassIdentity G.T.transfer.val (G.invariant t - G.stable t) O.C' := by
    intro S hS f g hg
    rw [← hCI S hS f]
    exact hq G.T.transfer.val S hS f g hg
  refine ⟨classes, fun hR hsep c hc => ?_⟩
  obtain ⟨-, hind⟩ := hi hb G.P R hR hsep
  obtain ⟨-, -, hnot⟩ := hind t c
  obtain ⟨hprod, -, hempty⟩ := hnot hc
  -- Proper products contribute nothing on symmetric tests.
  have products : ∀ e (g : (O.B.Y e).D.space), g.val ∈ (O.B.Y e).D.symmetric (O.σ e) →
      (O.B.Y e).component (G.T.transfer.val ∘ (O.B.M e).T.transfer.val) (O.C' e) c g = 0 := by
    intro e g hg
    by_contra h
    exact hprod (O.product c e g hg h)
  -- Every test lies at some admissible level.
  have level : ∀ f : G.X.D.space,
      ∃ S, ∃ _ : G.X.V ⊆ S, ∃ fS : G.X.Level S, includeLevel fS = f := by
    intro f
    obtain ⟨b, hb⟩ := f.property.2.2.2
    obtain ⟨S, hVS, hlev⟩ := (hl G.X.D G.X.U.K G.X.levels).2.1 b G.X.V
    exact ⟨S, hVS, ⟨f.val, (hlev S le_rfl).2 _ f.property hb⟩, rfl⟩
  have stable : ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
      G.X.component G.T.transfer.val (G.invariant t) c f =
        G.X.component G.T.transfer.val (G.stable t) c f := by
    intro f hf
    obtain ⟨S, hS, fS, rfl⟩ := level f
    choose g hgs hgm using O.symmetric _ hf
    have h := DFunLike.congr_fun (classes S hS fS g fun e _ => hgm e) c
    rw [LinearMap.sub_apply, Finsupp.mapDomain_sub, Finsupp.sub_apply,
      Finsupp.finsetSum_apply] at h
    rw [HeckeStage.component_eq_mapDomain, HeckeStage.component_eq_mapDomain, ← sub_eq_zero,
      h]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h0 := products e (g e) (hgs e)
    rw [HeckeStage.component_eq_mapDomain] at h0
    rw [Finsupp.smul_apply, smul_eq_mul, HeckeMatching.classTerm, h0, mul_zero]
  refine ⟨products, stable, fun T => ?_⟩
  let _ := T.regular
  -- Lower-degree support empties every proper selection in the fibre.
  have empty : ∀ S h, let J := G.D.level S h
      T.H.EmptyProper J (J.fibre (G.T.transfer.val ∘ classOf) t c) :=
    fun S h => hempty T.H (G.D.level S h) G.T.transfer.val (T.proper c S h)
  -- The invariant component is the global discrete trace on every test.
  have trace : G.D.IsTrace G.T.transfer.val t c
      (G.X.component G.T.transfer.val (G.invariant t) c) := by
    intro f
    refine ⟨T.traceClass c f, ?_⟩
    obtain ⟨S, hS, fS, rfl⟩ := level f
    obtain ⟨M, ⟨hM, -, hcmp⟩, -⟩ := (hsp hfr hj ho hl hdis G.X T.H S (G.D.level S hS) t O.I
      O.U (G.invariant t) (T.spectral S hS) O.trace O.classes G.T.transfer.val c).2
      T.ordinary G.D rfl (T.partition.cover t c) (T.traceClass c)
    obtain ⟨-, -, -, -, hzero, hsplit, -⟩ := hcmp fS
    rw [hsplit, hzero (empty S hS), add_zero]
    exact (hM (includeLevel fS)).2
  exact ⟨empty, trace,
    ((hdis hl G.X G.D G.T.transfer.val t c (T.partition.cover t c) (T.traceClass c)).2 _).1 trace,
    stable⟩

end Langlands.Stabilization.Global
