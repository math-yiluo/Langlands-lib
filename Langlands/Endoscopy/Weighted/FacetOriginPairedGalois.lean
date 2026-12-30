import Langlands.Endoscopy.Weighted.FacetOriginGaloisLifts
import Langlands.Endoscopy.Weighted.FacetOriginTameCoords
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusAction
import Langlands.Endoscopy.Weighted.FacetGeometricPieces
import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetWeightImageProof

/-! # Comparing the corrected Galois actions on translated reduction fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme OriginCoords TransportGeneration
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {S : SplitChart R k} {t : Transport R k} {v : ToralPoint D ℚ}

local notation "kbar" => AlgebraicClosure k

omit [Finite k] in
/-- The split realization, composed with the residue automorphism, acts on the
whole special fibre compatibly with both the torus and the adjoint action. -/
theorem SplitChart.Realizes.exists_semilinear (hs : S.Realizes t v) (hr : S.Rational)
    (τ : TameOperator k) :
    ∃ Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G,
      IntertwinesAdjoint S t v τ Φ ∧
      ∀ z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        ∃ z' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
          Φ (S.point z) = S.point z' ∧ ∀ χ : D.X,
            τ.gamma (Lie.characterValue (S.L.weight χ) z : kbar) =
              (Lie.characterValue (S.L.weight (t.weight τ χ)) z' : kbar) := by
  obtain ⟨ϑ, _, g, hT, hLie⟩ := hs τ
  let α := S.p.toSplitPinning.basedRootDatumAutLift ϑ
  refine ⟨(S.autPointsHom α).comp
    ((MulAut.conj g).toMonoidHom.comp (Lie.affineMap S.G τ.gamma.toAlgHom)), ?_, ?_⟩
  · have he (z : Residues R k) : S.autLie α (adjoint S.G kbar g (τ.gamma • S.expand z)) =
        S.expand (sAct t v τ z) := by
      rw [SplitChart.smul_expand hr]
      exact hLie _
    intro x z z' hx
    have hn : τ.gamma • adjoint S.G kbar x (S.expand z) =
        adjoint S.G kbar (τ.gamma • x) (τ.gamma • S.expand z) :=
      adjoint_naturality S.G τ.gamma.toAlgHom x _
    rw [← he, ← he, hx, hn, ← conj_adjoint S.G g, autLie_adjoint]
    rfl
  · intro z
    obtain ⟨z', hz', he⟩ := hT (S.torusGalois τ.gamma z)
    refine ⟨z', ?_, fun χ => ?_⟩
    · change S.autPoints α (g * (τ.gamma • S.point z) * g⁻¹) = S.point z'
      rw [S.smul_point]
      exact hz'
    · rw [← S.characterValue_torusGalois, he]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : C.OriginModel S}
  {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {N : E.OriginModel S}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

/-- A common tame operator preserves equality of reductions, even when the
local fields and their origin models differ. -/
theorem Chart.OriginModel.reduce_eq_of_galois (hs : S.Realizes t v) (hr : S.Rational)
    (ht : C.Realizes t) (ht' : E.Realizes t) (hv : t.Position v)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    {h' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'} (hh' : E.Shift v h')
    {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/L)}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ')
    {x y : M.model.integralSections} {x' y' : N.model.integralSections}
    (hy : M.IsGaloisImage σ (C.originCorrection h σ) x y)
    (hy' : N.IsGaloisImage σ' (E.originCorrection h' σ') x' y')
    (hx : M.reduce x = N.reduce x') : M.reduce y = N.reduce y' := by
  obtain ⟨Φ, hΦ, hT⟩ := hs.exists_semilinear hr τ
  rw [M.reduce_of_isGaloisImage σ _ (M.exists_isGaloisImage ht hσ hv hh) Φ
        (M.adjoint_reduce_conj_tame ht hv hσ hh Φ hΦ)
        (M.exists_isGaloisImage_torus ht hσ h Φ hT) x y hy,
      N.reduce_of_isGaloisImage σ' _ (N.exists_isGaloisImage ht' hσ' hv hh') Φ
        (N.adjoint_reduce_conj_tame ht' hv hσ' hh' Φ hΦ)
        (N.exists_isGaloisImage_torus ht' hσ' h' Φ hT) x' y' hy', hx]

namespace OriginFibre

/-- Corrected Galois action on integral sections amounts to ordinary Galois
action before the shift. -/
theorem shifted_generic {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {σ : Gal(K/F)} {s y : M.model.integralSections}
    {x : GeometricLie.Points K C.G}
    (hs : M.model.integralPointMap s = sectionsEquiv C.G (C.point h * x * (C.point h)⁻¹))
    (hy : M.IsGaloisImage σ (C.originCorrection h σ) s y) :
    M.model.integralPointMap y = sectionsEquiv C.G (C.point h * (σ • x) * (C.point h)⁻¹) := by
  apply (sectionsEquiv C.G).symm.injective
  unfold Chart.OriginModel.IsGaloisImage at hy
  rw [hy, hs, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    Chart.originCorrection, smul_mul', smul_mul', smul_inv']
  group

/-- Transfer stability of a translated fibre from a fixed point on the first
side and a comparison of the shifted coboundaries of the two translations. -/
theorem translated_stable (hs : S.Realizes t v) (hr : S.Rational)
    (ht : C.Realizes t) (ht' : E.Realizes t) (hv : t.Position v)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    {h' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'} (hh' : E.Shift v h')
    {z : GeometricLie.Points kbar S.G}
    {a x : GeometricLie.Points K C.G} {a' : GeometricLie.Points K' E.G}
    (hx : x ∈ fibre M h z) (hfix : ∀ σ : Gal(K/F), σ • (a * x) = a * x)
    (hmatch : ∀ (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/L)),
      τ.RealizedBy B σ → τ.RealizedBy B' σ' → ∀ d : M.model.integralSections,
      M.model.integralPointMap d =
        sectionsEquiv C.G (C.point h * (a⁻¹ * (σ • a)) * (C.point h)⁻¹) →
      ∃ d' : N.model.integralSections, N.model.integralPointMap d' =
        sectionsEquiv E.G (E.point h' * (a'⁻¹ * (σ' • a')) * (E.point h')⁻¹) ∧
        N.reduce d' = M.reduce d) :
    ∀ σ' : Gal(K'/L), ∀ u ∈ (fun b => a' * b) '' fibre N h' z,
      σ' • u ∈ (fun b => a' * b) '' fibre N h' z := by
  rintro σ' _ ⟨x', ⟨s', hs', hg'⟩, rfl⟩
  obtain ⟨s, hsz, hg⟩ := hx
  obtain ⟨τ, hσ'⟩ := WeightImage.exists_realizedBy B' σ'
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  obtain ⟨y, hy⟩ := M.exists_isGaloisImage ht hσ hv hh s
  obtain ⟨y', hy'⟩ := N.exists_isGaloisImage ht' hσ' hv hh' s'
  have he := Chart.OriginModel.reduce_eq_of_galois hs hr ht ht' hv hh hh' hσ hσ'
    hy hy' (hsz.trans hs'.symm)
  have hd : M.model.integralPointMap (s * y⁻¹) =
      sectionsEquiv C.G (C.point h * (a⁻¹ * (σ • a)) * (C.point h)⁻¹) := by
    have hf := hfix σ
    rw [smul_mul'] at hf
    have ha : σ • a = a * x * (σ • x)⁻¹ := by rw [← hf, mul_inv_cancel_right]
    rw [map_mul, map_inv, hg, shifted_generic hg hy, ← map_inv, ← map_mul, ha]
    congr 1
    group
  obtain ⟨d', hd', hred⟩ := hmatch τ σ σ' hσ hσ' (s * y⁻¹) hd
  refine ⟨a'⁻¹ * (σ' • (a' * x')), ⟨d' * y', ?_, ?_⟩, mul_inv_cancel_left _ _⟩
  · rw [map_mul, hred, map_mul, map_inv, he, inv_mul_cancel_right, hsz]
  · rw [map_mul, hd', shifted_generic hg' hy', ← map_mul, smul_mul']
    congr 1
    group

end OriginFibre

end Langlands.Endoscopy.Weighted.Facet
