import Langlands.Stabilization.Global.HeckeComparison
import Langlands.Stabilization.Global.HeckeInterpolation

/-! # Stable Hecke components and comparison at a fixed radius: proof

The stable expansions are built by induction on `HeckeStage.StableReduction`,
subtracting the expansion of the endoscopic sum from the trace expansion.
Stability of the level coefficients follows from finite interpolation by
spherical multipliers (`HeckeSpectrum.ExpandsAt.project`). Regrouping is a
computation with `Finsupp.mapDomain`. The comparison uses the uniqueness parts
of `HeckeDescentStatement`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u v

variable {F : Type} [Field F] [NumberField F]

/-- Spherical closure of the levels, read off from a level expansion. -/
private theorem closed_of_expandsAt {X : HeckeStage F} {I : X.D.space →ₗ[ℂ] ℂ}
    {P : X.U.LevelParts X.D} (E : ExpandsAt X.V I P) :
    ∀ S, X.V ⊆ S → ∀ (h : X.U.SphericalTest S) (f : X.Level S),
      ∃ u : X.Level S, u.val = convolve h f.val :=
  fun S hS h f => (E.eigen S hS f h).imp fun _ hu => hu.1

/-- If the transform of `h` is the indicator of `c` on the support of the
coefficients of `g`, then the form at the convolution of `g` by `h` is the
coefficient of `g` at `c`. -/
private theorem apply_convolve_eq {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {U : HeckeSpectrum F G} {D : HeckeData F G} {V S : Finset (FinitePlace F)}
    {I : D.space →ₗ[ℂ] ℂ} {P : U.LevelParts D}
    (E : ExpandsAt V I P) (hS : V ⊆ S) (g w : D.atLevel U.K S) (h : U.SphericalTest S)
    (hw : w.val = convolve h g.val) (c : U.CAAt D S)
    (hh : ∀ a ∈ (P S g).support, transform h a.val = if a = c then 1 else 0) :
    I (includeLevel w) = P S g c := by
  obtain ⟨w', hw', ew⟩ := E.eigen S hS g h
  obtain rfl : w' = w := Subtype.ext (hw'.trans hw.symm)
  have sub : (P S w').support ⊆ (P S g).support := by
    intro a ha
    rw [Finsupp.mem_support_iff, ew] at ha
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ha)
  rw [← E.total S hS w', Finsupp.sum_of_support_subset _ sub _ (by simp),
    Finset.sum_congr rfl fun a ha => by rw [ew, hh a ha]]
  by_cases hc : P S g c = 0
  · simp [hc]
  · simp [hc]

/-- A level expansion of a stable form has stable coefficients at every
admissible level, provided the spherical algebra acts on the stable quotient. -/
theorem HeckeStage.stableAt_of_expandsAt (X : HeckeStage F) {L : X.D.space →ₗ[ℂ] ℂ}
    {P : X.U.LevelParts X.D} (E : ExpandsAt X.V L P) (hL : X.Stable L)
    (hX : X.Spherical) : ∀ S, X.V ⊆ S → X.StableAt S (P S) := by
  intro S hS f g hfg
  ext c
  obtain ⟨h, u, hu, hLu, hsel⟩ :=
    E.project hS f id c (↑(P S g).support) (Finset.finite_toSet _)
  obtain ⟨w, hw, -⟩ := E.eigen S hS g h
  have hLw := apply_convolve_eq E hS g w h hw c fun a ha =>
    by convert hsel a (Finset.mem_coe.mpr ha) using 2; exact Iff.rfl
  rw [Finsupp.mapDomain_id] at hLu
  rw [← hLu, ← hLw]
  exact hL _ _ (hX S hS h f g u w hfg hu hw)

/-- Any two tests lie in a common level containing `X.V`. -/
private theorem exists_common_level (hlev : HeckeLevelsStatement) (X : HeckeStage F)
    (f g : X.D.space) :
    ∃ S, X.V ⊆ S ∧ f.val ∈ X.D.atLevel X.U.K S ∧ g.val ∈ X.D.atLevel X.U.K S := by
  obtain ⟨-, hb, -⟩ := hlev X.D X.U.K X.levels
  obtain ⟨-, -, -, bf, hbf⟩ := f.property
  obtain ⟨-, -, -, bg, hbg⟩ := g.property
  obtain ⟨Sf, hVf, hf⟩ := hb bf X.V
  obtain ⟨Sg, hVg, hg⟩ := hb bg X.V
  exact ⟨Sf ∪ Sg, hVf.trans Finset.subset_union_left,
    (hf _ Finset.subset_union_left).2 f.val f.property hbf,
    (hg _ Finset.subset_union_right).2 g.val g.property hbg⟩

/-- Stability of the level coefficients gives stability of the global ones. -/
theorem HeckeStage.stable_of_stableAt (hlev : HeckeLevelsStatement) (X : HeckeStage F)
    {L : X.D.space →ₗ[ℂ] ℂ} {P : X.U.LevelParts X.D} {A : X.U.ClassParts X.D}
    (E : Expands X.V L P A) (hP : ∀ S, X.V ⊆ S → X.StableAt S (P S)) : X.Stable A := by
  intro f g hfg
  obtain ⟨S, hS, hf, hg⟩ := exists_common_level hlev X f g
  have key := congrArg (Finsupp.mapDomain classOf) (hP S hS ⟨f.val, hf⟩ ⟨g.val, hg⟩ hfg)
  rw [E.group S hS, E.group S hS] at key
  exact key

/-- First assertion: every form with a stable reduction has stable expansions. -/
theorem HeckeStage.stableExpansion_of_reduction (hlev : HeckeLevelsStatement)
    (hdesc : HeckeDescentStatement) (hterm : HeckeTermStatement)
    (hsum : HeckeSumStatement.{u,v}) {X : HeckeStage F} {L : X.D.space →ₗ[ℂ] ℂ}
    (hL : HeckeStage.StableReduction.{u} X L) : ∃ P A, X.StableExpansion L P A := by
  induction hL with
  | @subtract X E B I L P L' trace stable spherical transfer total proper ih =>
    choose P' A' hPA using ih
    obtain ⟨-, P₁, A₁, E₁, -, -, -, -⟩ :=
      hsum hlev hdesc hterm B transfer (closed_of_expandsAt trace) (I - L) L' P' A' total hPA
    have E₀ : ExpandsAt X.V L (fun S => P S - P₁ S) := by
      refine ⟨trace.good, fun S hS f => ?_, fun S hS b => ?_, fun S hS f h => ?_⟩
      · rw [LinearMap.sub_apply, Finsupp.sum_sub_index (fun _ _ _ => rfl), trace.total S hS f,
          E₁.total S hS f, LinearMap.sub_apply, sub_sub_cancel]
      · obtain ⟨C, hC⟩ := trace.bound S hS b
        obtain ⟨C₁, hC₁⟩ := E₁.bound S hS b
        refine ⟨C ∪ C₁, fun f hf => ?_⟩
        rw [LinearMap.sub_apply]
        exact Finsupp.support_sub.trans (Finset.union_subset_union (hC f hf) (hC₁ f hf))
      · obtain ⟨g, hg, eg⟩ := trace.eigen S hS f h
        obtain ⟨g₁, hg₁, eg₁⟩ := E₁.eigen S hS f h
        obtain rfl : g₁ = g := Subtype.ext (hg₁.trans hg.symm)
        refine ⟨g₁, hg, fun c => ?_⟩
        simp only [LinearMap.sub_apply, Finsupp.coe_sub, Pi.sub_apply]
        rw [eg, eg₁, mul_sub]
    obtain ⟨-, -, ⟨A₀, hA₀, -⟩, -⟩ := hdesc hlev X.U X.D X.levels X.V L _ E₀
    have hP₀ := X.stableAt_of_expandsAt E₀ stable spherical
    exact ⟨_, A₀, E₀, hA₀, hP₀, X.stable_of_stableAt hlev hA₀ hP₀⟩

/-- Second assertion: regrouping a global expansion along any map. -/
theorem HeckeStage.grouped_of_expands (X : HeckeStage F) {I : X.D.space →ₗ[ℂ] ℂ}
    {P : X.U.LevelParts X.D} {A : X.U.ClassParts X.D} (E : Expands X.V I P A)
    {Q : Type v} (q : ↥(X.U.CA X.D) → Q) : X.Grouped q I A where
  total f := by
    simp only [HeckeStage.regroup, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), E.total f]
  bound b := by
    obtain ⟨C, hC⟩ := E.bound b
    refine ⟨C.image q, fun f hf => ?_⟩
    simp only [HeckeStage.regroup, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_support.trans (Finset.image_subset_image (hC f hf))
  fibre f c := by
    simp only [HeckeStage.component, HeckeStage.regroup, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    simp only [Finsupp.single_apply]
  stable hA c f g hfg := by
    simp only [HeckeStage.component, HeckeStage.regroup, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.lapply_apply]
    rw [hA f g hfg]

/-- Third assertion: the comparison of the trace expansion with the endoscopic sum. -/
theorem HeckeStage.comparison (hlev : HeckeLevelsStatement)
    (hdesc : HeckeDescentStatement) (hterm : HeckeTermStatement)
    (hsum : HeckeSumStatement.{u,v}) (X : HeckeStage F) {E : Type u} (B : HeckeSystem X E)
    (I : X.D.space →ₗ[ℂ] ℂ) (P : X.U.LevelParts X.D) (L : B.Forms)
    (trace : ExpandsAt X.V I P) (hB : B.Admissible) (total : B.Total I L) :
    ∃ A, Expands X.V I P A ∧
      (∀ M, AutomorphicAt X.V M P → AutomorphicSupport M A) ∧
      ∀ (P' : B.Levels) (A' : B.Classes),
        (∀ e, (B.Y e).StableExpansion (L e) (P' e) (A' e)) →
        B.LevelIdentity P P' ∧ B.ClassIdentity id A A' ∧
          ∀ {Q : Type v} (q : ↥(X.U.CA X.D) → Q), B.ClassIdentity q A A' := by
  obtain ⟨-, huniq, ⟨A, hA, hAu⟩, haut⟩ := hdesc hlev X.U X.D X.levels X.V I P trace
  refine ⟨A, hA, haut A hA, fun P' A' hPA => ?_⟩
  obtain ⟨-, P₂, A₂, E₂, hA₂, hlevel, hid, hq⟩ :=
    hsum hlev hdesc hterm B hB (closed_of_expandsAt trace) I L P' A' total hPA
  have eqP : ∀ S, X.V ⊆ S → P S = P₂ S := fun S hS => huniq X.V P₂ E₂ S hS hS
  have hA₂' : Expands X.V I P A₂ :=
    ⟨hA₂.total, hA₂.bound, fun S hS f => by rw [eqP S hS]; exact hA₂.group S hS f⟩
  obtain rfl : A₂ = A := hAu A₂ hA₂'
  refine ⟨fun S hS f g hg a => ?_, hid, fun q => hq q⟩
  rw [eqP S hS]
  exact hlevel S hS f g hg a

/-- Proof of `HeckeComparisonStatement`. -/
theorem heckeComparison : HeckeComparisonStatement.{u,v} := by
  intro hlev hdesc hterm hsum F _ _ X
  exact ⟨fun L hL => HeckeStage.stableExpansion_of_reduction hlev hdesc hterm hsum hL,
    fun I P A hE Q q => X.grouped_of_expands hE q,
    fun B I P L trace hB total _ => X.comparison hlev hdesc hterm hsum B I P L trace hB total⟩

end Langlands.Stabilization.Global
