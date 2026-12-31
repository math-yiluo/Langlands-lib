import Langlands.Endoscopy.LocalDuality.ReductiveDualityProof

/-! # A maximal torus surjecting on local first cohomology over a nonarchimedean field -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

open scoped _root_.CategoryTheory.MonObj

universe u

variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)

include hG in
/-- The elliptic Weyl twist construction works for every connected reductive group. -/
theorem exists_ellipticChoice_of_reductive : ∃ a : Choice F G, IsEllipticChoice F K a := by
  obtain ⟨a⟩ := nonempty_choice F G hG
  obtain ⟨hAff, I, hI, P, hP, hred, hsep, ρ, hρo, hρ⟩ := scTorusRootDatum F K G hG a
  obtain ⟨w, hw, hcoc, hfix⟩ :=
    EllipticWeylTwistProof.ellipticWeylTwist F K I _ _ P hred hsep ρ hρo
  have hsc := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  obtain ⟨n, hn, hncoc, hθ⟩ := NormalizerCocycleLift.normalizerCocycleLift F K a.cover hsc
    a.scTorus a.scInclusion a.scInclusion_isMaximalTorus I P hP ρ hρ w hw hcoc hfix
  choose θ hθN hθ using hθ
  obtain ⟨b, e, he⟩ :=
    NormalizerCocycleRealizationReductionProof.normalizerCocycleRealizationReduction
      preimageTorusCentralizer F K G hG a n θ hn hncoc hθN
  refine ⟨b, fun ν hν => ?_⟩
  have h0 : e.symm ν = 0 := by
    refine hfix _ fun σ => e.injective ?_
    have h := he σ⁻¹ (e.symm ν)
    rw [hθ σ⁻¹, inv_inv, LinearEquiv.apply_symm_apply, hν] at h
    exact h.trans (e.apply_symm_apply ν).symm
  simpa using congrArg e h0

include hG in
/-- A fixed elliptic torus accounts for all continuous classes via the local invariant. -/
theorem surjective_schemeH1Map_of_elliptic (a : Choice F G) (ha : IsEllipticChoice F K a) :
    Function.Surjective (schemeH1Map F K a.inclusion) := by
  have hinv : ReductiveInvariant.{u} :=
    reductiveInvariant torusDuality torusFundamental cocenterClasses localCocycleComparison
      cocenterH1 cocenterInvariant regularZExtension zExtensionLift zExtensionRefinement
      zExtensionClasses
  intro x
  obtain ⟨b, hb, _⟩ := ((hinv F K).1 G hG).1 x
  obtain ⟨c, hc⟩ := (ellipticProjection torusFundamental).1 F K G hG a ha b
  obtain ⟨v, rfl⟩ := (torusFundamental F K a.torus a.isMaximal.1).2.1.surjective c
  obtain ⟨d, hd, _⟩ := (torusDuality F K a.torus a.isMaximal.1).1.2.2.1
  obtain ⟨y, rfl⟩ := d.surjective v
  have hy := (hinv F K).2 a.torus a.isMaximal.1 d hd y
  refine ⟨y, ((hinv F K).1 G hG).2.1 _ _ b ?_ hb⟩
  rw [← hc]
  exact ((hinv F K).1 a.torus.toGrp a.isMaximal.1.isConnectedReductive_of_fieldSplitting).2.2
    G hG a.inclusion y _ hy

end Langlands.Endoscopy.LocalDuality
