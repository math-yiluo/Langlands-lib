import Langlands.Global.SimilitudeIsomorphicCovolume
import Langlands.Global.SimilitudeInnerTwistTraceHaar
import Langlands.Analysis.Local.OpenImageWeilFibration
import Mathlib.Algebra.Ring.Action.ConjAct

/-! # Conjugation invariance and counting quotients for trace products -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.QuotientIntegration
open scoped TensorProduct
namespace Langlands.Shimura.AlgebraInvolution

section Conjugation
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (τ : AlgebraInvolution R A)

/-- The algebra automorphism induced by conjugation by a similitude. -/
def similitudeConjugation (g : τ.similitudes) : A ≃ₐ[R] A :=
  MulSemiringAction.toAlgEquiv R A (ConjAct.toConjAct (τ.underlyingUnit g))

theorem similitudeConjugation_apply (g : τ.similitudes) (x : A) :
    τ.similitudeConjugation g x = (g.val.1 : A) * x * ↑g.val.1⁻¹ := rfl

theorem similitudeConjugation_intertwines (g : τ.similitudes) (x : A) :
    τ.similitudeConjugation g (τ x) = τ (τ.similitudeConjugation g x) := by
  let a := g.val.1
  let c := scalarUnits (A := A) g.val.2
  have ha : a * τ.units a = c := (τ.mem_similitudes_iff_units g.val).mp g.property
  have ht : τ.units a = a⁻¹ * c := by rw [← ha, inv_mul_cancel_left]
  have hc : (c:A) * ((a:A) * τ x * ↑a⁻¹) = (a:A) * τ x * ↑a⁻¹ * c :=
    (Algebra.commutes (g.val.2:R) _)
  change (a:A) * τ x * ↑a⁻¹ = τ ((a:A) * x * ↑a⁻¹)
  rw [apply_mul, apply_mul, ← units_val, ← units_val τ a, units_inv, ht,
    mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
  apply (Units.mul_right_inj c).mp
  rw [hc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

private theorem similitudesEquiv_conjugation (g x : τ.similitudes) :
    similitudesEquiv τ τ (τ.similitudeConjugation g) (τ.similitudeConjugation_intertwines g) x =
      g * x * g⁻¹ := by
  refine Subtype.ext (Prod.ext (Units.ext rfl) ?_)
  change Units.map (RingHom.id R).toMonoidHom x.val.2 = g.val.2 * x.val.2 * g.val.2⁻¹
  rw [mul_comm g.val.2, mul_inv_cancel_right]
  exact Units.ext rfl

end Conjugation

private theorem right_of_conjugation {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    (h : ∀ g : G, μ.map (fun x => g⁻¹ * x * g) = μ) : μ.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have e : (fun x : G => x * g) = (g * ·) ∘ (fun x => g⁻¹ * x * g) := by
    funext x; simp [mul_assoc]
  rw [e, ← Measure.map_map (measurable_const_mul _) ((measurable_const_mul _).mul_const _),
    h, map_mul_left_eq_self]

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B)
attribute [local instance] finiteAdelicBorel
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace
private local instance : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩
local notation "Af" => FiniteAdeles ℚ

theorem realSliceTraceHaar_right : σ.realSliceTraceHaar.IsMulRightInvariant := by
  let := σ.realSliceTraceHaar_spec.1
  apply right_of_conjugation
  intro g
  let τ := σ.baseChange ℝ
  let f := similitudeRealSliceEquiv σ σ (τ.similitudeConjugation (g⁻¹).val)
    (τ.similitudeConjugation_intertwines (g⁻¹).val)
  have he : (fun x : σ.realSlice => g⁻¹ * x * g) = ⇑f := by
    funext x
    apply Subtype.ext
    change (g.val : τ.similitudes)⁻¹ * x.val * g.val =
      similitudesEquiv τ τ (τ.similitudeConjugation g.val⁻¹) (τ.similitudeConjugation_intertwines g.val⁻¹) x.val
    rw [similitudesEquiv_conjugation, inv_inv]
  rw [he]
  let := f.isHaarMeasure_map σ.realSliceTraceHaar
  exact σ.realSliceTraceHaar_spec.2.haar_eq (σ.realSliceTraceHaar_spec.2.map_of_algEquiv σ σ
    (τ.similitudeConjugation (g⁻¹).val) (τ.similitudeConjugation_intertwines (g⁻¹).val))

theorem finiteAdelicHaar_right {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG)
    (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (μ : Measure σ.FiniteAdelicPoints) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  apply right_of_conjugation
  intro g
  let τ := σ.baseChange Af
  let f := finiteAdelicSimilitudesEquiv σ σ (τ.similitudeConjugation g)
    (τ.similitudeConjugation_intertwines g)
  have he : (fun x : σ.FiniteAdelicPoints => g⁻¹ * x * g) = ⇑f.symm := by
    funext x
    apply f.injective
    rw [f.apply_symm_apply]
    change similitudesEquiv τ τ _ _ (g⁻¹ * x * g) = x
    rw [similitudesEquiv_conjugation]
    simp [mul_assoc]
  rw [he]
  have hc : AreFiniteCongruenceTraceCompatible σ σ μ μ Λ :=
    similitudeCongruenceVolumeOrderIndependence B σ μ inferInstance Λ Λ hfg hspan hfg hspan
  exact (hc.eq_map hfg hspan (τ.similitudeConjugation g) (τ.similitudeConjugation_intertwines g)).symm

/-- Existence of a counting quotient with prescribed finite Haar and real
trace density one, using any full order to test conjugation invariance. -/
theorem exists_sliceTraceQuotient {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG)
    (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (μ : Measure σ.FiniteAdelicPoints) [μ.IsHaarMeasure] :
    ∃ ν : Measure (LeftQuotient σ.rationalSliceSubgroup),
      IsCompatible σ.rationalSliceSubgroup (σ.sliceProductMeasure σ.realSliceTraceHaar μ)
        Measure.count ν := by
  let : T2Space σ.SlicePoints := σ.slicePoints_t2Space
  let : LocallyCompactSpace σ.SlicePoints := σ.slicePoints_locallyCompactSpace
  let : DiscreteTopology σ.rationalSliceSubgroup :=
    SetLike.isDiscrete_iff_discreteTopology.mp σ.isDiscrete_rationalSliceSubgroup
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (σ.Points ℝ) := KottwitzLocal.points_secondCountableTopology σ ℝ
  let : SecondCountableTopology σ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (σ.realSlice : Set (σ.Points ℝ))
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology σ Af
  let : SecondCountableTopology σ.SlicePoints :=
    inferInstanceAs (SecondCountableTopology (σ.realSlice × σ.FiniteAdelicPoints))
  let : T2Space Af := t2Space_finiteAdeles ℚ
  let : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
  let : LocallyCompactSpace σ.FiniteAdelicPoints := σ.points_locallyCompactSpace Af
  let := σ.realSliceTraceHaar_spec.1
  let := σ.realSliceTraceHaar_right
  let := σ.finiteAdelicHaar_right hfg hspan μ
  let e : (σ.realSlice × σ.FiniteAdelicPoints) ≃ₜ* σ.SlicePoints := ContinuousMulEquiv.refl _
  let m := σ.realSliceTraceHaar.prod μ
  have he : Measurable (e : _ → σ.SlicePoints) := e.continuous.measurable
  let : (m.map e).IsHaarMeasure := e.isHaarMeasure_map m
  have : (m.map e).IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    have heq : (· * g) ∘ e = e ∘ (· * e.symm g) := rfl
    rw [Measure.map_map (measurable_mul_const _) he, heq,
      ← Measure.map_map he (measurable_mul_const _), map_mul_right_eq_self]
  exact compatibleMeasureExists_counting σ.rationalSliceSubgroup (m.map e)

end Langlands.Shimura.AlgebraInvolution
