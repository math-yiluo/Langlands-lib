import Langlands.Geometry.Perverse.FourierWeightDetection
import WeilConjectures.WeilSheaf.UpperStarId
import WeilConjectures.WeilSheaf.FourierTraceAux

/-! # Changing variables in Fourier weight tests -/

noncomputable section
universe u
open AlgebraicGeometry AlgebraicGeometry.WeilComplex CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

local notation "D" => derivedLowerShriek k ℓ

section
variable {Y X : Scheme.{u}} [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]

lemma compactComp (K : WeilComplex k ℓ Y) :
    Nonempty (((D) (Y ↘ Spec (.of k))).obj K ≅ ((D) (X ↘ Spec (.of k))).obj (((D) f).obj K)) := by
  obtain ⟨a⟩ := nonempty_iso_derivedLowerShriek_of_eq (k₀ := k) (l := ℓ) (comp_over f (Spec (.of k))).symm
  obtain ⟨b⟩ := nonempty_iso_derivedLowerShriek_comp (k₀ := k) (l := ℓ) f (X ↘ Spec (.of k))
  exact ⟨(a ≪≫ b).app K⟩

omit [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))] in
lemma reflectFinitePush [IsFinite f] {K : WeilComplex k ℓ Y}
    (h : (((D) f).obj K).IsMixedOfWeightsAtMost ι w) : K.IsMixedOfWeightsAtMost ι w :=
  ((finiteWeightDetection k ℓ ι _ _ f).2.2.1 K w).mp
    (h.of_iso (derivedLowerShriekObjIsoDerivedLowerStar f K))

end

section
variable {Y X V U : Scheme.{u}} [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [V.Over (Spec (.of k))] [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))] [QuasiCompact (V ↘ Spec (.of k))] [IsSeparated (V ↘ Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]

omit [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))] in
lemma compactPullTensor (q : Y ⟶ X) (r : U ⟶ X) (a : V ⟶ Y) (b : V ⟶ U)
    [q.IsOver (Spec (.of k))] [r.IsOver (Spec (.of k))] [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
    (c : IsPullback a b q r) (G : WeilSheaf k ℓ U) (hG : G.IsLisse) (K : WeilComplex k ℓ Y)
    (h : (((D) (V ↘ Spec (.of k))).obj ((tensorLisse ((WeilSheaf.upperStar b).obj G)
      (hG.upperStar b)).obj ((upperStar a).obj K))).IsMixedOfWeightsAtMost ι w) :
    (((D) (U ↘ Spec (.of k))).obj ((tensorLisse G hG).obj
      ((upperStar r).obj (((D) q).obj K)))).IsMixedOfWeightsAtMost ι w := by
  obtain ⟨e⟩ := nonempty_iso_derivedLowerShriek_upperStar (k₀ := k) (l := ℓ) q r b a c
  obtain ⟨t⟩ := nonempty_iso_derivedLowerShriek_tensorLisse b G hG
  have h' := h.of_iso (compactComp b _).some
  exact h'.of_iso (((D) (U ↘ Spec (.of k))).mapIso
    ((t.symm.app ((upperStar a).obj K)) ≪≫ (tensorLisse G hG).mapIso (e.symm.app K)))

end

section
variable (ψ : AddChar k (PadicAlgCl ℓ))
    {T U : Scheme.{u}} [T.Over (Spec (.of k))] [U.Over (Spec (.of k))] [IsFinite (T ↘ Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]

lemma fourierAt (t : T ⟶ affineLine k) (u : U ⟶ affinePlane k) (r : U ⟶ T)
    [t.IsOver (Spec (.of k))] [u.IsOver (Spec (.of k))] [r.IsOver (Spec (.of k))]
    [LocallyOfFiniteType r] [QuasiCompact r] [IsSeparated r]
    (c : IsPullback u r (affinePlane.snd k) t) (K : WeilComplex k ℓ (affineLine k))
    (h : (((D) (U ↘ Spec (.of k))).obj ((tensorLisse ((WeilSheaf.upperStar u).obj (fourierKernel ψ))
      ((isLisse_fourierKernel ψ).upperStar u)).obj
        ((upperStar (u ≫ affinePlane.fst k)).obj K))).IsMixedOfWeightsAtMost ι w) :
    ((upperStar t).obj ((fourierTransform ψ).obj K)).IsMixedOfWeightsAtMost ι (w + 1) := by
  let P := upperStar (k₀ := k) (l := ℓ) (affinePlane.fst k)
  let H := tensorLisse (fourierKernel ψ) (isLisse_fourierKernel ψ)
  let M := H.obj (P.obj K)
  obtain ⟨e⟩ := nonempty_iso_derivedLowerShriek_upperStar (k₀ := k) (l := ℓ)
    (affinePlane.snd k) t r u c
  obtain ⟨d⟩ := nonempty_iso_tensorLisse_comp_upperStar u (fourierKernel ψ) (isLisse_fourierKernel ψ)
  let G := tensorLisse ((WeilSheaf.upperStar u).obj (fourierKernel ψ))
    ((isLisse_fourierKernel ψ).upperStar u)
  let s : G.obj ((upperStar (u ≫ affinePlane.fst k)).obj K) ≅ (upperStar u).obj M :=
    G.mapIso ((upperStarCompIso u (affinePlane.fst k)).app K) ≪≫ d.symm.app (P.obj K)
  have ht := h.of_iso (((D) (U ↘ Spec (.of k))).mapIso s ≪≫ (compactComp r _).some)
  have hb := reflectFinitePush (T ↘ Spec (.of k)) ht
  have hs := (hb.of_iso (e.symm.app M)).shift (1 : ℤ)
  rw [Int.cast_one] at hs
  exact hs.of_iso (((upperStar t).commShiftIso (1 : ℤ)).symm.app
    (((D) (affinePlane.snd k)).obj M))

end
end Langlands.Geometry.Perverse.WeightAmplification
