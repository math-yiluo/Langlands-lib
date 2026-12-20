import Langlands.Endoscopy.Weighted.LieSplitting
import Langlands.Endoscopy.Weighted.LieMatchingDual

/-! # Matching torus points from Lie splitting data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Nonstandard ConnectedCentreDatum LieLatticePoints StableOrbit LocalDuality
open Multiplicative Ramification.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u i j

variable {F L K : Type u} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum.{i,j,j}} {U : LieTorusTwist D (L ≃ₐ[F] L)}

namespace LieTorusTwist

/-- The centralizer cocharacter identification over a finite splitting field. -/
structure Coordinates (U : LieTorusTwist D (L ≃ₐ[F] L))
    (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  split : IsSplitTorus (baseChanged F L T).toGrp
  ident : D.Y ≃+ latticeRepresentation F L T
  transport : ∀ σ y, ident (U.original σ y) = (latticeRepresentation F L T).ρ σ (ident y)

/-- Precomposition by the inverse Weyl correction on the character lattice. -/
def correctPoint (U : LieTorusTwist D (L ≃ₐ[F] L)) (σ : L ≃ₐ[F] L)
    (a : LieLatticePoints (galoisMap F L K) K U.pinned.weights) :
    LieLatticePoints (galoisMap F L K) K U.pinned.weights :=
  (coords _ _ _).symm ((coords _ _ _ a).comp
    ((U.pinned.weights σ).comp (U.weights σ⁻¹)).toAddMonoidHom.toMultiplicative)

namespace Coordinates

variable (Z : U.Coordinates T)
  {S V : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  (p : LieSplitting S x (affinePoints T.toGrp (CommAlgCat.of F K)))

/-- An element of the geometric centralizer with prescribed character values. -/
def point : LieLatticePoints (galoisMap F L K) K U.pinned.weights ≃* isotropy S x :=
  (coords _ _ _).trans <| (coords _ _ U.weights).symm.trans <|
    (U.chart T (lieSplitOver T Z.split K) (extendIdentification T Z.split Z.ident K)).symm.trans
      p.e.symm

theorem point_correct (τ : K ≃ₐ[F] K)
    (a : LieLatticePoints (galoisMap F L K) K U.pinned.weights) :
    Z.point p (U.correctPoint (galoisMap F L K τ) (τ • a)) = τ • Z.point p a := by
  let e := U.chart T (lieSplitOver T Z.split K) (extendIdentification T Z.split Z.ident K)
  apply p.e.injective
  rw [p.he]
  apply e.injective
  rw [U.chart_extend_smul T (lieSplitOver T Z.split K) Z.split Z.ident Z.transport]
  have h (b : LieLatticePoints (galoisMap F L K) K U.pinned.weights) :
      e (p.e (Z.point p b)) = (coords _ _ U.weights).symm (coords _ _ _ b) := by
    simp only [point, e, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [h, h]
  apply (coords _ _ U.weights).injective
  apply MonoidHom.ext
  intro z
  let σ := galoisMap F L K τ
  change τ • coords _ _ U.pinned.weights a
      (ofAdd (U.pinned.weights σ⁻¹ (U.pinned.weights σ (U.weights σ⁻¹ z.toAdd)))) =
    τ • coords _ _ U.pinned.weights a (ofAdd (U.weights σ⁻¹ z.toAdd))
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- Transport to the pinned torus by the element in the splitting invariant. -/
def pin : LieLatticePoints (galoisMap F L K) K U.pinned.weights →* S :=
  (MulAut.conj p.g).toMonoidHom.comp ((isotropy S x).subtype.comp (Z.point p).toMonoidHom)

variable (hn : ∀ (τ : K ≃ₐ[F] K) a, p.n τ * (Z.point p a).val * (p.n τ)⁻¹ =
    (Z.point p (U.correctPoint (galoisMap F L K τ) a)).val)

include hn in
theorem pin_smul (τ : K ≃ₐ[F] K) (a : LieLatticePoints (galoisMap F L K) K U.pinned.weights) :
    Z.pin p (τ • a) = τ • Z.pin p a := by
  let δ := p.g⁻¹ * (τ • p.g)
  have hδ : p.n τ * δ ∈ isotropy S x := by
    have h := (isotropy S x).mul_mem ((isotropy S x).inv_mem (p.r τ).property) (p.mem τ)
    rw [mul_assoc _ (p.n τ), inv_mul_cancel_left] at h
    exact h
  have hc : Commute (p.n τ * δ) ((τ • Z.point p a).val) := by
    have h : Commute (⟨p.n τ * δ, hδ⟩ : isotropy S x) (τ • Z.point p a) := by
      apply p.e.injective
      rw [map_mul, map_mul, mul_comm]
    exact congrArg Subtype.val h
  have he := hn τ (τ • a)
  rw [Z.point_correct] at he
  have he' : (Z.point p (τ • a)).val = δ * ((τ • Z.point p a).val) * δ⁻¹ := by
    apply mul_left_cancel (a := p.n τ)
    rw [mul_inv_eq_iff_eq_mul] at he
    rw [he, ← mul_assoc, ← mul_assoc, hc.eq]
    group
  change p.g * (Z.point p (τ • a)).val * p.g⁻¹ = τ • (p.g * (Z.point p a).val * p.g⁻¹)
  rw [he', smul_mul', smul_mul', smul_inv']
  change p.g * (δ * (τ • (Z.point p a).val) * δ⁻¹) * p.g⁻¹ = _
  unfold δ
  group

/-- Use the splitting torus for any orbit factor with this stabilizer chart. -/
def matchingChart
    (hn : ∀ (τ : K ≃ₐ[F] K) a, p.n τ * (Z.point p a).val * (p.n τ)⁻¹ =
      (Z.point p (U.correctPoint (galoisMap F L K τ) a)).val)
    (hz : ∀ a, (∀ i, coords _ _ U.pinned.weights a (ofAdd (D.datum.root i)) = 1) →
      (Z.point p a).val ∈ Subgroup.center S)
    (d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))) (he : d.e = p.e)
    (hc : Subgroup.center S ≤ isotropy S x) : LieMatchingChart T U d hc where
  split := Z.split
  ident := Z.ident
  transport := Z.transport
  pin := Z.pin p
  equivariant := Z.pin_smul p hn
  agree a ha := by
    have hm := hz a (fun i => ha ⟨D.datum.root i, D.datum.rootSpanMem ℤ i |>.property⟩)
    have hp : Z.pin p a = (Z.point p a).val := by
      change p.g * (Z.point p a).val * p.g⁻¹ = _
      rw [Subgroup.mem_center_iff.mp hm, mul_inv_cancel_right]
    have hp' : Z.pin p a ∈ Subgroup.center S := hp.symm ▸ hm
    refine ⟨hp', ?_⟩
    rw [he, show (⟨Z.pin p a, hc hp'⟩ : isotropy S x) = Z.point p a from Subtype.ext hp]
    simp only [point, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

variable [IsSepClosure F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The orbit character computed directly from the matching parameter. -/
def tate (K : Type u) [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
    [IsSepClosure F K] (hT : IsTorus T.toGrp) (κ : fixedDual U.original) : TorusH1 F K T →* ℂˣ :=
  descendedTate F K T hT (U.dualEquiv T Z.split Z.ident Z.transport K κ)

theorem tate_eq (hT : IsTorus T.toGrp) (κ : fixedDual U.original)
    (s : fixedDual (torusAction F K T))
    (hs : ∀ y, s.val (ofAdd (extendIdentification T Z.split Z.ident K y)) = κ.val (ofAdd y)) :
    Z.tate K hT κ = descendedTate F K T hT s := by
  unfold tate
  rw [(U.dualEquiv_eq_iff T Z.split Z.ident Z.transport κ s).mpr hs]

end Coordinates
end LieTorusTwist
end Langlands.Endoscopy.Weighted
