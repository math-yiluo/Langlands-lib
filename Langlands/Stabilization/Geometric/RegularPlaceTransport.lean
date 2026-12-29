import Langlands.Stabilization.Geometric.RegularPlaceQuotient
import Langlands.Stabilization.Geometric.LeviProjectionTable

/-! Local normalization of ordinary summands in the projected stable rows. -/

noncomputable section

open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical

universe u w
namespace Langlands.Stabilization.Geometric
open OrbitalLift GeometricTests Ordinary.RationalTest
attribute [local instance] orbitMeasurableSpace orbitBorelSpace

namespace OrbitalLift
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [T2Space H]
    {x : H} {μ σ : Measure H}

/-- Local Weil normalization with the stabilizer measure recorded on the ambient group. -/
def WithImage {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {x : H} (m : QuotientMeasure x) (μ σ : Measure H) : Prop :=
  ∃ (vol : Measure (twistedCentralizer (MonoidHom.id _) x))
    (_ : vol.IsHaarMeasure) (_ : vol.IsMulRightInvariant),
    vol.map Subtype.val = σ ∧ IsCompatible _ μ vol m.ν

omit [T2Space H] in
private theorem compare_cosets {C C' : Subgroup H} (h : C = C') (hc : IsClosed (C : Set H))
    {v : Measure C} {v' : Measure C'} [v.IsHaarMeasure] [v.IsMulRightInvariant]
    [v'.IsMulRightInvariant]
    (hv : v.map Subtype.val = v'.map Subtype.val)
    {n : @Measure (LeftQuotient C) (borel _)} {n' : @Measure (LeftQuotient C') (borel _)}
    (hn : letI := borel (LeftQuotient C); letI : BorelSpace (LeftQuotient C) := ⟨rfl⟩
          IsCompatible C μ v n)
    (hn' : letI := borel (LeftQuotient C'); letI : BorelSpace (LeftQuotient C') := ⟨rfl⟩
           IsCompatible C' μ v' n')
    (f : LeftQuotient C → ℂ) (f' : LeftQuotient C' → ℂ) (b : ℂ)
    (he : ∀ g : H, f' (Quotient.mk _ g) = b * f (Quotient.mk _ g)) :
    (∫ q, f' q ∂n') = b * ∫ q, f q ∂n := by
  subst C'
  let := borel (LeftQuotient C)
  have : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  obtain rfl : v = v' := (MeasurableEmbedding.subtype_coe hc.measurableSet).map_injective hv
  obtain rfl := IsCompatible.unique hc hn hn'
  have e : f' = fun q => b * f q := funext fun q => Quotient.inductionOn q he
  rw [e, integral_const_mul]

variable {m : QuotientMeasure x}

theorem WithImage.central (hm : WithImage m μ σ) (k : H) (hk : ∀ g, Commute k g)
    {n : QuotientMeasure (k * x)} (hn : WithImage n μ σ)
    (f : H → ℂ) (b : ℂ) (hf : ∀ y, f (k * y) = b * f y) :
    orbitalIntegral (k * x) n.ν f = b * orbitalIntegral x m.ν f := by
  obtain ⟨v,hv,hr,ev,hw⟩ := hm
  obtain ⟨v',_,_,ev',hw'⟩ := hn
  refine compare_cosets (centralizer_mul x k hk).symm
    (isClosed_twistedCentralizer (MonoidHom.id H) continuous_id x) (ev.trans ev'.symm)
    hw hw' (twistedOrbitFunction (MonoidHom.id H) x f)
    (twistedOrbitFunction (MonoidHom.id H) (k * x) f) b ?_
  intro g
  change f (g⁻¹ * (k * x) * g) = b * f (g⁻¹ * x * g)
  rw [← mul_assoc, ← (hk g⁻¹).eq, mul_assoc, mul_assoc, hf, mul_assoc]

omit [LocallyCompactSpace H] [T2Space H] in
theorem WithImage.move [μ.IsHaarMeasure] (hm : WithImage m μ σ) (g : H) :
    WithImage (m.move g) μ (σ.map (fun a => g⁻¹ * a * g)) := by
  obtain ⟨v,hv,hr,rfl,hw⟩ := hm
  let e := twistedCentralizerConj (MonoidHom.id H) g x
  refine ⟨v.map e,e.isHaarMeasure_map v,?_,?_,?_⟩
  · exact map_twistedCentralizerConj_isMulRightInvariant (MonoidHom.id H) g x v
  · have ha : Measurable (fun a : H => g⁻¹ * a * g) := by fun_prop
    erw [Measure.map_map measurable_subtype_coe e.continuous.measurable,
      Measure.map_map ha measurable_subtype_coe]
    rfl
  · exact isCompatible_twistedQuotientConj (MonoidHom.id H) g x v μ m.ν hw

theorem WithImage.conjugate [μ.IsHaarMeasure] (hm : WithImage m μ σ) (g : H)
    (k : H) (hk : ∀ a, Commute k a) {n : QuotientMeasure (k * MulAut.conj g x)}
    (hn : WithImage n μ (σ.map (fun a => g * a * g⁻¹)))
    (f : H → ℂ) (b : ℂ) (hf : ∀ y, f (k * y) = b * f y) :
    orbitalIntegral (k * MulAut.conj g x) n.ν f = b * orbitalIntegral x m.ν f := by
  have aux (y : H) (m' : QuotientMeasure y)
      (h : WithImage m' μ (σ.map (fun a => g * a * g⁻¹)))
      (e : orbitalIntegral y m'.ν f = orbitalIntegral x m.ν f)
      (p : QuotientMeasure (k * y)) (hp : WithImage p μ (σ.map (fun a => g * a * g⁻¹))) :
      orbitalIntegral (k * y) p.ν f = b * orbitalIntegral x m.ν f :=
    (h.central k hk hp f b hf).trans (congrArg (b * ·) e)
  have hx : MulAut.conj g x = twistedConj (MonoidHom.id H) g⁻¹ x := by
    simp [twistedConj, MulAut.conj_apply]
  revert n
  rw [hx]
  apply aux _ (m.move g⁻¹) _ (m.move_eval g⁻¹ f)
  simpa only [inv_inv] using hm.move g⁻¹

end OrbitalLift

open scoped CategoryTheory.MonObj
open RegularOrbit StableShift
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  pointSigma pointSigma_borel

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V}

theorem LeviPlaceTests.heckeFactor (D : LeviPlaceTests.{u,w} ζ K) (i : V)
    (f : (D.tests i).Test) : HeckeFactor ζ K i (D.embed i f) := by
  rcases i with ⟨a | v,h⟩
  · exact f.property.1
  exact LocalLeviTests.hecke D.unitary v (D.chart v h) (D.frame ⟨.inr v,h⟩) K h f

namespace HaarFamily
variable (P : HaarFamily W V) (i : V)

/-- Ordinary integral referred to the same central translate throughout a stable fibre. -/
def summand (ζ : W.Character) (p : (M.localGroup i.val).toMultipleGroup.points)
    (m : QuotientMeasure p.2) (f : (M.localGroup i.val).toMultipleGroup.points → ℂ) : ℂ :=
  (ζ.localCharacter i.val (offset (W.localTorus i.val) p) : ℂ) *
    orbitalIntegral p.2 m.ν (fun a => f ⟨p.1,a⟩)

set_option maxHeartbeats 1200000 in
theorem summand_eq {p q : (M.localGroup i.val).toMultipleGroup.points}
    {m : QuotientMeasure p.2} {n : QuotientMeasure q.2}
    (hm : P.LocalAt i p.1 m) (hn : P.LocalAt i q.1 n)
    (h : q ∈ localOrbit W i p) (hq : Free (W.localTorus i.val) q)
    {f : (M.localGroup i.val).toMultipleGroup.points → ℂ} (hf : HeckeFactor ζ K i f) :
    summand i ζ q n f = summand i ζ p m f := by
  obtain ⟨z,g,rfl⟩ := h
  have hz := (Rel.of_conj (W.localTorus i.val) p.1 p.2 g z).offset_eq hq
  let k := rationalPoints.map ((W.localTorus i.val).embed p.1) z
  have hk (a) : Commute k a := commute_of_mem_center ((W.localTorus i.val).central p.1 _ z) a
  have hμ := P.haar i p.1
  have hm' : WithImage m (P.ambient i p.1) (P.image i p.1 p.2) := hm
  have hn' : WithImage n (P.ambient i p.1)
      ((P.image i p.1 p.2).map (fun a => g * a * g⁻¹)) := by
    rw [← P.transport i p.1 p.2 g z]
    exact hn
  have he := hm'.conjugate g k hk hn' (fun a => f ⟨p.1,a⟩)
    (ζ.localCharacter i.val z : ℂ)⁻¹ (fun a => hf.central p.1 a z)
  unfold summand
  rw [hz, map_mul, Units.val_mul]
  change _ * orbitalIntegral (k * MulAut.conj g p.2) n.ν (fun a => f ⟨p.1,a⟩) = _
  rw [he, mul_comm (ζ.localCharacter i.val z : ℂ), mul_assoc,
    mul_inv_cancel_left₀ (Units.ne_zero _)]

theorem summand_weight (D : LeviMeasuredPlaces.{u,w} ζ K)
    (q : (D.places.tests i).Index) (f : (D.places.tests i).Test) :
    (P.weights D i q : ℂ)⁻¹ * (D.places.tests i).orbital q f =
      summand i ζ ⟨(D.argument i q).j,(D.argument i q).y⟩ (P.reference D i q)
        (D.places.embed i f) := by
  rw [← (D.local_value i q f).2, integral_scale (D.argument i q).m (P.reference D i q)]
  change ((scaleUnit (D.argument i q).m (P.reference D i q) *
    (ζ.localCharacter i.val (D.pointShift i q))⁻¹ : ℂˣ) : ℂ)⁻¹ * _ = _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left₀ (Units.ne_zero _)]
  rfl

end HaarFamily
end Langlands.Stabilization.Geometric
