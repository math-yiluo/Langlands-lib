import Langlands.Geometry.Perverse.CleanAt

/-! # Nonpositivity of the compact Fourier tests on a punctured line -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {k E : Type u} [Field k] [Field E] [Fintype k] [Fintype E]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k).Prime]
    [Fact (ringChar E ≠ ℓ)] [Fact (ringChar E).Prime]
    {X Y T V U : Over (Spec (.of k))}
    [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]

set_option maxHeartbeats 1800000 in
private lemma punctureBoundAt (f : Spec (.of E) ⟶ Spec (.of k)) [IsFinite f] [Etale f]
    (s : X.left ⟶ Spec (.of E)) (hs : s ≫ f = X.hom)
    (p : Y ⟶ X) (q : Y.left ⟶ affineLine E)
    (c : IsPullback p.left q s (affineLine E ↘ Spec (.of E)))
    (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffineHom j.left]
    (b : U.left ⟶ (fourierPuncturedLine E).left)
    (cj : IsPullback j.left b q (puncturedLineInclusion E))
    (n : ℕ) [NeZero n] {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1)
    (A : Db ℓ Y.left) (a : V ⟶ Y) (r : V ⟶ T) (t : T ⟶ X) [Etale t.left]
    (ca : IsPullback a r p t) (ha : le ℓ V.left 0 ((pull ℓ a.left).obj A))
    (P : Db ℓ V.left) (ht : TrivialOnCover P) (hd : IsDualizable P.obj) (x : T.left)
    (hx : CleanAt p (q ⁻¹' (Set.range (puncturedLineInclusion E))ᶜ) A (t.left x)) :
    LineBoundAt r ((pull ℓ a.left).obj ((boundedConstructibleLowerShriek ℓ j).obj
      ((pull ℓ j.left).obj A ⊗ (pull ℓ b).obj (boundedConstructibleKummerLine E ℓ n hζ χ))) ⊗ P) x := by
  obtain ⟨S, D, _, _, _, _, _, _, i, g, u, W, hi, hs', hm, d, hw, hl⟩ :=
    CleanAt.pullback ca hx (Set.mapsTo_preimage a.left _)
  refine ⟨S, D, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, i, g, u, hi, hm, d, ?_⟩
  let v := (i ≫ t).left ≫ s
  have hv : v ≫ f = S.hom := by unfold v; rw [Category.assoc, hs, Over.w]
  have : Smooth (v ≫ f) := hv.symm ▸ hs'
  have : Smooth v := smooth_cancel_etale v f
  have : IsImmersion g.left := MorphismProperty.of_isPullback (d.flip.map (Over.forget _)) hi
  have c' : IsPullback (g ≫ a).left u.left p.left (i ≫ t).left :=
    (d.paste_horiz ca).map (Over.forget _)
  have hc := c'.flip.paste_vert c
  let K := boundedConstructibleKummerLine E ℓ n hζ χ
  let B := (boundedConstructibleLowerShriek ℓ j).obj ((pull ℓ j.left).obj A ⊗ (pull ℓ b).obj K)
  let e := pullPair g ((pull ℓ a.left).obj B) P ≪≫
    whiskerRightIso (pullTwice g.left a.left B) ((pull ℓ g.left).obj P)
  apply (le ℓ S.left 0).prop_of_iso ((boundedConstructibleLowerShriek ℓ u).mapIso e.symm)
  refine le_puncturedPush f v hv u (g ≫ a) q hc j b cj n hζ χ hχ A ?_ _
    (ht.pull g.left) (dualizable_pull g.left hd) W hw ?_
  · exact (le ℓ D.left 0).prop_of_iso (pullTwice g.left a.left A) (le_pull ℓ g.left _ 0 ha)
  · exact dualizable_iso ((pull ℓ W.ι).mapIso (pullTwice g.left a.left A)) hl

set_option maxHeartbeats 1600000 in
/-- The clean condition need only hold over the image of critical support.
The additional coordinate over `k` gives the line bound away from that set. -/
lemma phaseUpper_of_clean (ψ : AddChar k (PadicAlgCl ℓ))
    (f : Spec (.of E) ⟶ Spec (.of k)) [IsFinite f] [Etale f]
    (s : X.left ⟶ Spec (.of E)) (hs : s ≫ f = X.hom)
    (p : Y ⟶ X) (q : Y.left ⟶ affineLine E)
    (c : IsPullback p.left q s (affineLine E ↘ Spec (.of E)))
    (q₀ : Y.left ⟶ affineLine k) (c₀ : IsPullback p.left q₀ X.hom (affineLine k ↘ Spec (.of k)))
    (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffineHom j.left]
    (b : U.left ⟶ (fourierPuncturedLine E).left)
    (cj : IsPullback j.left b q (puncturedLineInclusion E))
    (n : ℕ) [NeZero n] {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1)
    (A : Db ℓ Y.left) (h : le ℓ Y.left 0 A)
    (hc : ∀ x ∈ p.left '' criticalSupport A,
      CleanAt p (q ⁻¹' (Set.range (puncturedLineInclusion E))ᶜ) A x) :
    PhaseUpper ψ p ((boundedConstructibleLowerShriek ℓ j).obj
      ((pull ℓ j.left).obj A ⊗ (pull ℓ b).obj (boundedConstructibleKummerLine E ℓ n hζ χ))) := by
  intro T V _ _ _ _ _ _ t a r _ _ ca z _
  have : IsFinite a.left := MorphismProperty.of_isPullback ca.flip ‹IsFinite t.left›
  have cb := ca.flip.paste_vert c₀
  rw [t.w] at cb
  have ha := le_pull_integral ℓ a.left A 0 h
  let F := r.left '' criticalSupport ((pull ℓ a.left).obj A)
  have hf : F.Finite := (finite_criticalSupport V.hom ha).image r.left
  let P := phase (X := V) ψ z
  have ht : TrivialOnCover P := (fourierKernelTrivialOnCover k ℓ ψ).pull z
  have hd : IsDualizable P.obj := isDualizable_upperStar_arithmeticFourierKernel ψ z
  have ca' : IsPullback a r p t := IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext ca.w) ca
  apply le_lineShriek_of_critical r _ cb _ F hf
  · intro v hv
    have hv' := criticalSupport_tensor (X := V) ht hv
    have hvs := criticalSupport_integral a.left _ hv'
    have hy := criticalSupport_openTwist j A ((kummerTrivialOnCover E ℓ n hζ χ).pull b) hvs
    obtain ⟨i, hn, hb⟩ := hy
    refine ⟨v, ⟨i, fun h' ↦ hn ((stalkZero_pull_iff ℓ a.left A v i).mpr h'), ?_⟩, rfl⟩
    rwa [dim_closure_integral a.left v]
  · rintro _ ⟨v, hv, rfl⟩
    apply punctureBoundAt f s hs p q c j b cj n hζ χ hχ A a r t ca' ha P ht hd
    exact hc _ ⟨a.left v, criticalSupport_integral a.left A hv,
      congrArg (fun m : V.left ⟶ X.left ↦ m v) ca.w⟩

end Langlands.Geometry.Perverse.WeightAmplification
