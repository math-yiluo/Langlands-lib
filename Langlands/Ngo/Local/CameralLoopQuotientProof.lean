import Langlands.Ngo.Local.CameralLoopQuotient
import Langlands.Ngo.Local.CameralCentreProof
import Langlands.Ngo.Local.CameralQuotientProof
import Langlands.Ngo.Local.WeilReductionProof
import Langlands.Ngo.Local.CameralNormalization.Proof
import Langlands.CommutativeAlgebra.NormalizedCover.Proof
import Langlands.GroupScheme.Loop.NormalizedLoopsProof

/-! # The inverse image of the normalized sections with neutral reduction -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped Langlands.GroupScheme.HenselianComponents
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme.IntegralModel CommutativeAlgebra.NormalizedCover

private theorem transport_section {S Q : Type*} (q : S → Q) (hq : Function.Surjective q)
    {P : Prop} {A B : S → Prop} {T U : Q → Prop}
    (h : P ↔ ∃ x, T x ∧ U x) (ha : ∀ s, A s ↔ T (q s)) (hb : ∀ s, B s ↔ U (q s)) :
    P ↔ ∃ s, A s ∧ B s := by
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨x, ht, hu⟩
    obtain ⟨s, rfl⟩ := hq x
    exact ⟨s, (ha s).mpr ht, (hb s).mpr hu⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨q s, (ha s).mp hs, (hb s).mp ht⟩

set_option maxHeartbeats 2500000 in
theorem cameralLoopQuotient : CameralLoopQuotientStatement.{u,v} := by
  intro K _ _ D hb a hfin ha x hx h π
  obtain ⟨hW, hunit⟩ := weylOrderUnit K D.I D.X D.Y D.datum D.base hb
  have hnorm := CameralNormalization.cameralNormalization K D.I D.X D.Y D.datum D.base hb a ha
  have hfree := hnorm.choose_spec.1
  have hrank := hnorm.choose_spec.2.1
  have het := hnorm.choose_spec.2.2.1
  have hN := @normalization (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)
    _ _ _ _ _ _ _ _ hfin hfree het
  have hn := hN.2.2.2.1.1
  have : Module.Finite (PowerSeries K) (normalizedCameral a) := hN.2.2.2.2.1
  let _ : Algebra (PowerSeries K) (monodromyField π) := inferInstance
  let _ : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
  let _ := discResidue K
  obtain ⟨r, s, hr, -, hp, ht⟩ := hnorm.choose_spec.2.2.2 x hx h
  have hs : ∀ w ∈ π.range, ∀ b, s (r (normalizedAction a w b)) = s (r b) :=
    fun w hw => (hp w).mpr hw
  have hc := cameralCentre D hb a hrank hn x h r s hr hs
  have hq := cameralQuotient D hb a hrank hn x h r s hr hs
  let f := hq.choose_spec.choose_spec.exists.choose
  have hf := hq.choose_spec.choose_spec.exists.choose_spec
  refine ⟨r, s, hr, hs, hc.choose, hc.choose_spec.choose, hc.choose_spec.choose_spec,
    f, fun p c ζ i hη hi m => hf.2.1 c ζ i hη hi p m, ?_⟩
  intro G _ j hj val
  have hl := normalizedLoops (cameralAction a) (characterAction D.datum) G j hj
  refine ⟨hl.1, hf.1.comp hl.1.surjective, ?_⟩
  intro H _ _ _ d g u
  have he := weilReduction (normalizedAction a) (characterAction D.datum) (s.comp r)
    hunit.ne_zero ht π (characterRep D π) (fun _ _ => rfl) hp H d
  let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
  let q := fun z : rationalPoints H => d.hom.app O (rationalPointEquiv (PowerSeries K) H.X z)
  have hsur : Function.Surjective q := (d.app O).groupIsoToMulEquiv.surjective.comp
    (rationalPointEquiv (PowerSeries K) H.X).surjective
  exact transport_section q hsur (hf.2.2 (weilLoop j u)) (hl.2.2 H d u) he

end Langlands.Ngo.Local
