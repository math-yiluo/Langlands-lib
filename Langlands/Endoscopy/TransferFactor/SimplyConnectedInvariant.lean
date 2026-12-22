import Langlands.Endoscopy.TransferFactor.TorusTransporter
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.Derived.SplitTorusTransport

/-! # Lifting transporter classes for a simply connected group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Langlands.Endoscopy.TransferFactor

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open GroupScheme LocalDuality TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
  (hG : IsSimplyConnected G)

local notation "R" => CommAlgCat.of F K
local notation "A" => CommAlgCat.of F F
local notation "πG" => a.covering ≫ a.derivedInclusion
local notation "πT" => CommGroupScheme.groupHom a.scToTorus

include hG in
/-- A simply connected ambient group identifies with its derived cover. -/
theorem isIso_derivedProjection : IsIso (πG) := by
  have hid : IsDerivedSubgroup (𝟙 G) :=
    ⟨(derivedSubgroup_total_admissible G).1,
      (SubgroupFunctor.range_id G).trans (semisimplePerfect F G hG.isSemisimple).symm⟩
  let hd := a.isCover.isDerivedSubgroup
  have he : (hd.iso hid).hom = a.derivedInclusion := by
    simpa only [Category.comp_id] using hd.iso_hom_comp hid
  have hπ := a.isCover.isSimplyConnectedCover
  apply hG.central_isogeny_isIso _ _ hπ.isSimplyConnected.isSemisimple
  rw [← he]
  exact hπ.isCentralIsogeny.comp_iso (hd.iso hid)

/-- The pullback identifies the full preimage torus with the original torus. -/
def scProjectionIso (hG : IsSimplyConnected G) : a.scTorus.toGrp ≅ a.torus.toGrp :=
  letI := isIso_derivedProjection F a hG
  letI : IsIso (πT) := inferInstanceAs (IsIso (pullback.snd (πG) a.inclusion))
  asIso (πT)

private theorem point_comp_inv {H J : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ≅ J) (x : affinePoints J R) :
    affinePointsTarget H f.hom R (affinePointsTarget J f.inv R x) = x := by
  change (x ≫ f.inv.hom.hom) ≫ f.hom.hom.hom = x
  rw [Category.assoc]
  exact (congrArg (fun b : J ⟶ J => x ≫ b.hom.hom) f.inv_hom_id).trans (Category.comp_id x)

private theorem target_smul {H J : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ J) (σ : K ≃ₐ[F] K) (x : affinePoints H R) :
    affinePointsTarget H f R (σ • x) = σ • affinePointsTarget H f R x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

include hG in
/-- Every torus transporter class is the projection of a relative class. -/
theorem isTorusTransporterClass_iff_exists_invariantClass
    (γG : affinePoints G A) (γT : affinePoints a.torus.toGrp A) (c : TorusH1 F K a.torus) :
    IsTorusTransporterClass F K a.inclusion γG γT c ↔
      ∃ y : TorusH1 F K a.scTorus, IsInvariantClass F K a γG γT y ∧
        torusH1Map F K a.scToTorus y = c := by
  constructor
  · rintro ⟨g, hg, z, hz, hc, hσ⟩
    let := isIso_derivedProjection F a hG
    let eG := asIso (πG)
    let eT := scProjectionIso F a hG
    let h := affinePointsTarget G eG.inv R g⁻¹
    have hh : coverPoints F K a h = g⁻¹ := point_comp_inv F K eG g⁻¹
    let f := affinePointsTarget a.torus.toGrp eT.inv R
    let w := mapCocycle f (target_smul F K _) z
    have hw (σ : K ≃ₐ[F] K) : affinePointsTarget a.scTorus.toGrp (πT) R (w.val σ) = z.val σ :=
      point_comp_inv F K eT (z.val σ)
    refine ⟨lcClass w (hz.comp f), ⟨w, hz.comp f, ⟨h, ?_, fun σ => ?_⟩, rfl⟩, ?_⟩
    · rw [hh, ← hg, inv_inv, ← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]
    · have hi : Function.Injective (coverPoints F K a) :=
        Function.LeftInverse.injective (g := affinePointsTarget G eG.inv R)
          (fun x => point_comp_inv F K eG.symm x)
      apply hi
      rw [← scTorusPoints_square, hw, map_mul, map_inv, target_smul, hh, smul_inv', inv_inv]
      exact hσ σ
    · have he : mapCocycle (affinePointsTarget a.scTorus.toGrp (πT) R)
          (target_smul F K _) w = z := Subtype.ext (funext hw)
      exact Subtype.ext ((congrArg (Quotient.mk _) he).trans hc)
  · rintro ⟨y, hy, rfl⟩
    exact hy.toTorus F K a

end Langlands.Endoscopy.TransferFactor
