import Langlands.Endoscopy.Weighted.FacetOriginPairedGalois
import Langlands.Endoscopy.Weighted.FacetOriginGaloisLifts
import Langlands.Endoscopy.Weighted.FacetOriginTameCoords
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusAction
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof
import Langlands.Endoscopy.Weighted.FacetMotionExtension

/-! # Tame Galois action on a reduction with different source and target shifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v w : ToralPoint D ℚ} {t : Transport R k} {S : SplitChart R k}
  {τ : TameOperator k}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

/-- Compatibility of a point map on the split group with the tame action on
adjoint coordinates and on the whole torus. -/
def SplitChart.TameAction (S : SplitChart R k) (t : Transport R k) (v : ToralPoint D ℚ)
    (τ : TameOperator k) (Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G) : Prop :=
  OriginCoords.IntertwinesAdjoint S t v τ Φ ∧
  ∀ z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
    ∃ z' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      Φ (S.point z) = S.point z' ∧ ∀ χ : D.X,
        τ.gamma (Lie.characterValue (S.L.weight χ) z : kbar) =
          (Lie.characterValue (S.L.weight (t.weight τ χ)) z' : kbar)

omit [Finite k] in
/-- A realization on a rational split chart gives the same map for use over
any ground field realizing this transport. -/
theorem SplitChart.exists_tame_action (hr : S.Rational) (hs : S.Realizes t v)
    (τ : TameOperator k) :
    ∃ Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G, S.TameAction t v τ Φ := by
  exact hs.exists_semilinear hr τ

namespace Chart.OriginModel

variable (M : C.OriginModel S) {σ : Gal((SeparableClosure F)/F)}

/-- Corrected tame transport of an integral section acts on its reduction by `Φ`. -/
theorem reduce_tame_action (ht : C.Realizes t) (hv : t.Position v) (hσ : τ.RealizedBy B σ)
    {a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (ha : C.Shift v a)
    {Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G}
    (hΦ : S.TameAction t v τ Φ) (x y : M.model.integralSections)
    (hy : M.IsGaloisImage σ (C.originCorrection a σ) x y) : M.reduce y = Φ (M.reduce x) := by
  have hstable := M.exists_isGaloisImage ht hσ hv ha
  have htorus := M.exists_isGaloisImage_torus ht hσ a Φ hΦ.2
  exact M.reduce_of_isGaloisImage σ (C.originCorrection a σ) hstable Φ
    (M.adjoint_reduce_conj_tame ht hv hσ ha Φ hΦ.1) htorus x y hy

end Chart.OriginModel

namespace Chart

/-- The standard torus shift prescribed on the full character lattice. -/
def FullShift (C : Chart R P) {v : ToralPoint D ℚ} (hv : TamePoint (ringChar k) v)
    (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : Prop :=
  ∀ χ, (Lie.characterValue (C.L.weight χ) a : K) = B.power (v χ) (hv χ)

theorem FullShift.shift {hv : TamePoint (ringChar k) v}
    {a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (ha : C.FullShift hv a) :
    C.Shift v a := fun _ => ⟨hv _, ha _⟩

theorem exists_fullShift (C : Chart R P) (hv : TamePoint (ringChar k) v) :
    ∃ a, C.FullShift hv a := by
  let f : D.X →+ Additive Kˣ := AddMonoidHom.mk'
    (fun χ => Additive.ofMul (Units.mk0 (B.power (v χ) (hv χ)) (B.power_ne_zero _ _)))
    fun χ ψ => by
      apply Additive.toMul.injective
      apply Units.ext
      change B.power _ (hv (χ + ψ)) = B.power _ (hv χ) * B.power _ (hv ψ)
      rw [← B.power_add (hv χ) (hv ψ)]
      congr 1
      exact map_add v χ ψ
  obtain ⟨a, ha⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C.p.isSplitTorus
    (f.comp C.L.weight.symm.toLinearMap.toAddMonoidHom)
  refine ⟨a, fun χ => ?_⟩
  refine (congrArg Units.val (ha (C.L.weight χ))).trans ?_
  change ((f (C.L.weight.symm (C.L.weight χ))).toMul : K) = _
  rw [C.L.weight.symm_apply_apply]
  rfl

namespace OriginModel

variable (M : C.OriginModel S) {σ : Gal((SeparableClosure F)/F)}
  {a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {hv : TamePoint (ringChar k) v} {hw : TamePoint (ringChar k) w}

private theorem point_ratio (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    C.point (b * a⁻¹) = C.point b * (C.point a)⁻¹ := by
  unfold Chart.point
  rw [MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv]
  group

private theorem value_ratio (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (χ : D.X) : (Lie.characterValue (C.L.weight χ) (b * a⁻¹) : K) =
      (Lie.characterValue (C.L.weight χ) b : K) / (Lie.characterValue (C.L.weight χ) a : K) := by
  unfold Lie.characterValue
  rw [MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, div_eq_mul_inv]

private theorem shift_quotient (ha : C.FullShift hv a) (hb : C.FullShift hw b)
    (χ : D.X) {d : ℚ} (hd : ¬ ringChar k ∣ d.den) (he : d = (w - v) χ) :
    (Lie.characterValue (C.L.weight χ) b : K) / (Lie.characterValue (C.L.weight χ) a : K) =
      B.power d hd := by
  rw [ha χ, hb χ, div_eq_iff (B.power_ne_zero _ _), ← B.power_add hd (hv χ)]
  congr 1
  rw [he, LinearMap.sub_apply, sub_add_cancel]

/-- The difference between the two correction terms is integral. Its reduction
is determined by the displacement and the tame inertia multiplier alone. -/
theorem exists_correction_ratio (ht : C.Realizes t) (hσ : τ.RealizedBy B σ)
    (ha : C.FullShift hv a) (hb : C.FullShift hw b) (hd : t.FixedDirection (w - v)) :
    ∃ (s : M.model.integralSections) (ζ : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar),
      (sectionsEquiv C.G).symm (M.model.integralPointMap s) =
        C.originCorrection b σ * (C.originCorrection a σ)⁻¹ ∧ M.reduce s = S.point ζ ∧
      ∀ χ, (Lie.characterValue (S.L.weight χ) ζ : kbar) = τ.multiplier (-(w - v) χ) := by
  obtain ⟨a', ea, va⟩ := ht.torus τ σ hσ a
  obtain ⟨b', eb, vb⟩ := ht.torus τ σ hσ b
  let c := b * b'⁻¹ * (a * a'⁻¹)⁻¹
  have hc (χ : D.X) : B.ReducesTo (Lie.characterValue (C.L.weight χ) c : K)
      (τ.multiplier (-(w - v) χ)) := by
    obtain ⟨ψ, rfl⟩ := (t.weight τ).surjective χ
    have hψ : ¬ ringChar k ∣ ((w - v) ψ).den := by
      rw [LinearMap.sub_apply, sub_eq_add_neg]
      exact not_dvd_den_add (hw ψ) (by simpa using hv ψ)
    have he : (Lie.characterValue (C.L.weight (t.weight τ ψ)) c : K) =
        B.power _ hψ / σ (B.power _ hψ) := by
      unfold c
      rw [value_ratio, value_ratio, value_ratio, ← va, ← vb]
      have h₁ := shift_quotient ha hb (t.weight τ ψ) hψ (hd τ ψ).symm
      have h₂ := shift_quotient ha hb ψ hψ rfl
      refine Eq.trans ?_ (congrArg₂ (fun x y : K => x / y) h₁ (congrArg σ h₂))
      rw [map_div₀]
      exact div_div_div_comm _ _ _ _
    rw [he, hd τ ψ]
    exact OriginCoords.reduces_power_ratio hσ hψ
  obtain ⟨s, ζ, hs, hz, hr⟩ := M.torus c (fun χ => (hc χ).choose)
  refine ⟨s, ζ, ?_, hr, fun χ => (hz χ).choose_spec.symm.trans (hc χ).choose_spec⟩
  rw [hs, MulEquiv.symm_apply_apply]
  unfold Chart.originCorrection
  rw [ea, eb]
  unfold c
  rw [point_ratio, point_ratio, point_ratio]

/-- The unshifted points whose translates by `b` on the left and `a⁻¹` on
the right are integral and have a specified reduction. -/
def ShiftedFibre (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (z : GeometricLie.Points kbar S.G) (g : GeometricLie.Points K C.G) : Prop :=
  ∃ s : M.model.integralSections, (sectionsEquiv C.G).symm (M.model.integralPointMap s) =
    C.point b * g * (C.point a)⁻¹ ∧ M.reduce s = z

variable {z : GeometricLie.Points (AlgebraicClosure k) S.G} {g : GeometricLie.Points (SeparableClosure F) C.G}

theorem shiftedFibre_unique {z' : GeometricLie.Points kbar S.G}
    (hx : M.ShiftedFibre a b z g) (hy : M.ShiftedFibre a b z' g) : z = z' := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact congrArg M.reduce (M.model.integralPointMap_injective
    ((sectionsEquiv C.G).symm.injective (hx.trans hy.symm)))

/-- The Galois translate of a point in the fibre has reduction given by
the tame map at the source followed by left translation at the target. -/
theorem shiftedFibre_smul (ht : C.Realizes t) (hp : t.Position v) (hσ : τ.RealizedBy B σ)
    (ha : C.FullShift hv a) (hb : C.FullShift hw b) (hd : t.FixedDirection (w - v))
    {Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G}
    (hΦ : S.TameAction t v τ Φ) (hx : M.ShiftedFibre a b z g) :
    ∃ ζ : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      (∀ χ, (Lie.characterValue (S.L.weight χ) ζ : kbar) = τ.multiplier (-(w - v) χ)) ∧
      M.ShiftedFibre a b (S.point ζ * Φ z) (σ • g) := by
  obtain ⟨x, hx, rx⟩ := hx
  obtain ⟨y, hy⟩ := M.exists_isGaloisImage ht hσ hp ha.shift x
  have ry := M.reduce_tame_action ht hp hσ ha.shift hΦ x y hy
  obtain ⟨s, ζ, hs, rs, hz⟩ := M.exists_correction_ratio ht hσ ha hb hd
  refine ⟨ζ, hz, s * y, ?_, by rw [map_mul, rs, ry, rx]⟩
  unfold IsGaloisImage at hy
  rw [map_mul, map_mul, hs, hy, hx, smul_mul', smul_mul', smul_inv']
  unfold Chart.originCorrection
  group

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {E : Chart R P'} (M' : E.OriginModel S)

/-- A rational point in the fibre over the first field implies that the
corresponding fibre over the second is Galois stable. -/
theorem shiftedFibre_galois (hr : S.Rational) (hs : S.Realizes t v)
    (ht : C.Realizes t) (ht' : E.Realizes t) (hp : t.Position v)
    (ha : C.FullShift hv a) (hb : C.FullShift hw b) (hd : t.FixedDirection (w - v))
    {a' b' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp (SeparableClosure F')}
    (ha' : E.FullShift hv a') (hb' : E.FullShift hw b')
    {m : rationalPoints C.G} (hm : M.ShiftedFibre a b z (geometricPoint C.G m))
    (σ' : Gal(SeparableClosure F'/F')) {g' : GeometricLie.Points (SeparableClosure F') E.G}
    (hg' : M'.ShiftedFibre a' b' z g') : M'.ShiftedFibre a' b' z (σ' • g') := by
  obtain ⟨τ, hσ'⟩ := WeightImage.exists_realizedBy B' σ'
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  obtain ⟨Φ, hΦ⟩ := SplitChart.exists_tame_action hr hs τ
  obtain ⟨ζ, hz, hx⟩ := M.shiftedFibre_smul ht hp hσ ha hb hd hΦ hm
  obtain ⟨ζ', hz', hx'⟩ := M'.shiftedFibre_smul ht' hp hσ' ha' hb' hd hΦ hg'
  have he : ζ' = ζ := S.torus_ext (fun χ => Units.ext ((hz' χ).trans (hz χ).symm))
  have hfix : σ • geometricPoint C.G m = geometricPoint C.G m := by
    change Lie.affineMap C.G σ.toAlgHom (Lie.affineMap C.G (Algebra.ofId F K) _) =
      Lie.affineMap C.G (Algebra.ofId F K) _
    rw [← Lie.affineMap_comp, show σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K from
      Subsingleton.elim _ _]
  rw [hfix] at hx
  rw [he, M.shiftedFibre_unique hx hm] at hx'
  exact hx'

end OriginModel
end Chart
end Langlands.Endoscopy.Weighted.Facet
