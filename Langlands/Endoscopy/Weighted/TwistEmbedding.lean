import Langlands.Endoscopy.Weighted.DiagramCommonClasses
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof

/-! # Rational image of the corrected embedding at a surviving twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramIntegralTwist
open GroupScheme GaloisPointComparison CharZeroLocalField LeviCoverIndexProof
open Langlands.Endoscopy.Weighted.Unramified

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G N : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type v} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {T : HyperspecialTwistData M B}
  {y : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  (W : DiagramIntegralTwist T y) (e : N ≅ T.D)

/-- The ordinary centralizer in pinned coordinates, followed by the
integral correction of the conjugation. -/
abbrev corrected : N ⟶ G := (e.hom ≫ T.i) ≫ W.c.hom

theorem corrected_mono : Mono (W.corrected e).hom.hom := by
  have hi : Mono T.i.hom.hom := by
    obtain ⟨-, C, c, j, hc, hj, he⟩ := T.neutral
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    have : Mono c.hom.hom := hc.1
    rw [← he, Grp.comp_hom_hom]
    infer_instance
  simp only [corrected, Grp.comp_hom_hom]
  infer_instance

set_option maxHeartbeats 600000 in
theorem corrected_geometric :
    (N.affinePointsTarget (W.corrected e) 𝔸).range = T.N.map (MulAut.conj y).toMonoidHom := by
  have hn : T.N.map (MulAut.conj W.d).toMonoidHom = T.N :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (T.N.le_normalizer W.neutral)
  have hc : T.N.map (G.affinePointsTarget W.c.hom 𝔸) = T.N.map (MulAut.conj y).toMonoidHom := by
    rw [W.conjugates, map_mul]
    exact (Subgroup.map_map T.N (MulAut.conj y).toMonoidHom
      (MulAut.conj W.d).toMonoidHom).symm.trans (by rw [hn])
  rw [← hc, HyperspecialTwistData.N, MonoidHom.map_range]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x ≫ e.hom.hom.hom, ?_⟩
    simp only [corrected, MonoidHom.comp_apply, affinePointsTarget_apply, Grp.comp_hom_hom,
      Category.assoc]
  · rintro ⟨x, rfl⟩
    refine ⟨x ≫ e.inv.hom.hom, ?_⟩
    simp only [corrected, MonoidHom.comp_apply, affinePointsTarget_apply, Grp.comp_hom_hom,
      Category.assoc]
    rw [← Category.assoc e.inv.hom.hom, ← Grp.comp_hom_hom, e.inv_hom_id,
      Grp.id_hom_hom, Category.id_comp]

/-- The corrected embedding has exactly the subgroup used in the
component count as its rational image. -/
theorem corrected_range [IsAffine N.X.left] [IsAffine G.X.left] :
    (rationalPoints.map (W.corrected e)).range =
      rationalTwistSubgroup (twistRationalMap F G) T.N y := by
  rw [rationalTwistSubgroup, ← W.corrected_geometric e]
  let f := W.corrected e
  have : Mono f.hom.hom := W.corrected_mono e
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨twistRationalMap F N x, (pointExtend_map (K := Ω) f x).symm⟩
  · rintro ⟨x, hx⟩
    change x ≫ f.hom.hom = pointExtend F Ω G z at hx
    have hfix (σ : Ω ≃ₐ[F] Ω) : GaloisPoint.conjugate F Ω N σ x = x := by
      apply (cancel_mono f.hom.hom).mp
      rw [← conjugate_comp f, hx, conjugate_pointExtend]
    obtain ⟨a, rfl⟩ := exists_pointExtend_eq N x hfix
    exact ⟨a, pointExtend_injective (K := Ω) G ((pointExtend_map f a).trans hx)⟩

end Langlands.Endoscopy.Weighted.DiagramIntegralTwist
