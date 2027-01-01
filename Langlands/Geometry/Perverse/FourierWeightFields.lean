import Langlands.Geometry.Perverse.FourierWeightFibers
import WeilConjectures.WeilSheaf.FourierTraceAux
import WeilConjectures.Mathlib.RingTheory.Etale.Field

/-! # Testing the Fourier integrals after finite extensions -/

noncomputable section
universe u

open AlgebraicGeometry AlgebraicGeometry.WeilComplex CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

local notation "D" => derivedLowerShriek k ℓ

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]

/-- Integrate on the product of `Y` with the spectrum of a finite extension.
The map to the plane has first coordinate `q` and constant second coordinate `t`
relative to the extension. -/
def FieldFourierTests (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (p : Y ⟶ X) (q : Y ⟶ affineLine k)
    [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))] [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : WeilComplex k ℓ Y) : Prop :=
  ∀ (L : Type u) [Field L] [Finite L] [Algebra k L] [Module.Finite k L]
    (t : specOver L ⟶ affineLine k) [t.IsOver (Spec (.of k))]
    (V : Scheme.{u}) [V.Over (Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    [QuasiCompact (V ↘ Spec (.of k))]
    [IsSeparated (V ↘ Spec (.of k))] (a : V ⟶ Y) (c : V ⟶ specOver L)
    [a.IsOver (Spec (.of k))] [c.IsOver (Spec (.of k))]
    [IsFinite a] [Etale a] (z : V ⟶ affinePlane k) [z.IsOver (Spec (.of k))],
    IsPullback a c (Y ↘ Spec (.of k)) (specOver L ↘ Spec (.of k)) →
    z ≫ affinePlane.fst k = a ≫ q → z ≫ affinePlane.snd k = c ≫ t →
    (((D) (a ≫ p)).obj ((tensorLisse ((WeilSheaf.upperStar z).obj (fourierKernel ψ))
      ((isLisse_fourierKernel ψ).upperStar z)).obj
        ((upperStar a).obj K))).IsMixedOfWeightsAtMost ι w

variable (p : Y ⟶ X) (q : Y ⟶ affineLine k) [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))]
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (ψ : AddChar k (PadicAlgCl ℓ)) {K : WeilComplex k ℓ Y}

omit [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] in
private lemma planeTestOfField (h : FieldFourierTests ι w p q ψ K)
    (L : Type u) [Field L] [Finite L] [Algebra k L] [Module.Finite k L]
    (t : specOver L ⟶ affineLine k) [t.IsOver (Spec (.of k))]
    {U V : Scheme.{u}} [U.Over (Spec (.of k))] [V.Over (Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))] [QuasiCompact (V ↘ Spec (.of k))]
    [IsSeparated (V ↘ Spec (.of k))] (u : U ⟶ affinePlane k) (r : U ⟶ specOver L)
    [u.IsOver (Spec (.of k))] [r.IsOver (Spec (.of k))]
    (a : V ⟶ Y) (b : V ⟶ U) [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
    [IsFinite a] [Etale a]
    (hu : IsPullback u r (affinePlane.snd k) t) (ha : IsPullback a b q (u ≫ affinePlane.fst k))
    (hv : IsPullback a (b ≫ r) (Y ↘ Spec (.of k)) (specOver L ↘ Spec (.of k))) :
    PlaneTest ι w p a b u ψ K := by
  unfold PlaneTest TestBound
  have h₁ : (b ≫ u) ≫ affinePlane.fst k = a ≫ q := (Category.assoc _ _ _).trans ha.w.symm
  have h₂ : (b ≫ u) ≫ affinePlane.snd k = (b ≫ r) ≫ t := by
    rw [Category.assoc, hu.w, Category.assoc]
  obtain ⟨e⟩ := nonempty_iso_tensorLisse_of_iso
    ((WeilSheaf.upperStarCompIso b u).app (fourierKernel ψ))
    ((isLisse_fourierKernel ψ).upperStar (b ≫ u)) (((isLisse_fourierKernel ψ).upperStar u).upperStar b)
  exact (h L t V a (b ≫ r) (b ≫ u) hv h₁ h₂).of_iso
    (((D) (a ≫ p)).mapIso (e.app ((upperStar a).obj K)))

private lemma testAtFieldPoint (h : FieldFourierTests ι w p q ψ K)
    (L : Type u) [Field L] [Finite L] [Algebra k L] [Module.Finite k L]
    (y : (affineLine k ↘ Spec (.of k)).fieldPoints L) (x : affineLine k)
    (hx : x ∈ Set.range (specOver.homOfFieldPoint y)) : Nonempty (FourierTestData ι w p q ψ K x) := by
  let t := specOver.homOfFieldPoint y
  have : Etale (specOver L ↘ Spec (.of k)) := by
    rw [specOver_over]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_isReduced_of_perfectField k L))
  let U := affinePlane.sndFiber y
  let u := affinePlane.sndFiber.fst y
  let r := affinePlane.sndFiber.snd y
  have hu : IsPullback u r (affinePlane.snd k) t := affinePlane.sndFiber.isPullback y
  have hplane : IsPullback (affinePlane.fst k) (affinePlane.snd k)
      (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) := IsPullback.of_hasPullback _ _
  have hc := hu.paste_horiz hplane
  rw [comp_over t (Spec (.of k))] at hc
  let f := u ≫ affinePlane.fst k
  let V := pullback q f
  let a : V ⟶ Y := pullback.fst q f
  let b : V ⟶ U := pullback.snd q f
  have ha : IsPullback a b q f := IsPullback.of_hasPullback _ _
  have hv := ha.paste_vert hc
  rw [comp_over q (Spec (.of k))] at hv
  let : V.Over (Spec (.of k)) := ⟨a ≫ Y ↘ Spec (.of k)⟩
  have : a.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : b.IsOver (Spec (.of k)) := ⟨by
    change b ≫ U ↘ Spec (.of k) = a ≫ Y ↘ Spec (.of k)
    rw [← comp_over f (Spec (.of k)), ← comp_over q (Spec (.of k)), ← Category.assoc, ← ha.w, Category.assoc]⟩
  have : IsFinite a := MorphismProperty.of_isPullback hv.flip inferInstance
  have : Etale a := MorphismProperty.of_isPullback hv.flip inferInstance
  have : LocallyOfFiniteType (V ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType (a ≫ Y ↘ Spec (.of k)))
  have : QuasiCompact (V ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact (a ≫ Y ↘ Spec (.of k)))
  have : IsSeparated (V ↘ Spec (.of k)) := inferInstanceAs (IsSeparated (a ≫ Y ↘ Spec (.of k)))
  have : LocallyOfFiniteType b := MorphismProperty.of_isPullback ha inferInstance
  have : QuasiCompact b := MorphismProperty.of_isPullback ha inferInstance
  have : IsSeparated b := MorphismProperty.of_isPullback ha inferInstance
  refine ⟨⟨specOver L, inferInstance, inferInstance, t, inferInstance, U, inferInstance,
    inferInstance, inferInstance, inferInstance, u, r, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, V, inferInstance, inferInstance, inferInstance,
    inferInstance, a, b, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hx, hu, ha, ?_⟩⟩
  exact planeTestOfField p q ψ h L t u r a b hu ha hv

set_option maxHeartbeats 1000000 in
/-- For the Fourier tests it suffices to use finite extensions of the ground field. -/
lemma fourierTestsOfFields (h : FieldFourierTests ι w p q ψ K) : FourierTests ι w p q ψ K := by
  intro x
  let L := (affineLine k).residueField x.1
  let : Finite L := x.2
  let := ((affineLine k ↘ Spec (.of k)).residueFieldAlgebraMap x.1).toAlgebra
  have : Module.Finite k L := Module.Finite.of_finite
  let y : (affineLine k ↘ Spec (.of k)).fieldPoints L := ⟨(affineLine k).fromSpecResidueField x.1,
    ((affineLine k ↘ Spec (.of k)).specMap_residueFieldAlgebraMap x.1).symm⟩
  let t := specOver.homOfFieldPoint y
  have hx : x.1 ∈ Set.range t := by
    change x.1 ∈ Set.range ((affineLine k).fromSpecResidueField x.1)
    rw [Scheme.range_fromSpecResidueField]
    exact Set.mem_singleton _
  exact testAtFieldPoint p q ψ h L y x.1 hx

end Langlands.Geometry.Perverse.WeightAmplification
