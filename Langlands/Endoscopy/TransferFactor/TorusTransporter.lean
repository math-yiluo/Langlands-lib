import Langlands.Endoscopy.TransferFactor.Invariant

/-! # Transporters on the maximal torus and the relative invariant -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.TransferFactor

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)

local notation "R" => CommAlgCat.of F K
local notation "A" => CommAlgCat.of F F
local notation "j" => affinePointsTarget T.toGrp i R

/-- Transport from a base element in the torus to a rational element of `G`,
using the left cocycle in `T(K)` itself. -/
def IsTorusTransporterClass (γG : affinePoints G A) (γT : affinePoints T.toGrp A)
    (c : TorusH1 F K T) : Prop :=
  ∃ h : affinePoints G R,
    h * j (GaloisPoint.extend F K T.toGrp γT) * h⁻¹ = GaloisPoint.extend F K G γG ∧
    ∃ z : Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp R), IsLocallyConstant z.val ∧
      Quotient.mk _ z = c.val ∧ ∀ σ, j (z.val σ) = h⁻¹ * (σ • h)

private theorem points_smul {H : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (σ : K ≃ₐ[F] K) (x : affinePoints H R) :
    affinePointsTarget H f R (σ • x) = σ • affinePointsTarget H f R x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

variable (a : AlgebraicFundamentalGroup.Choice F G)

/-- The projections from the preimage torus commute on geometric points. -/
theorem scTorusPoints_square (x : affinePoints a.scTorus.toGrp R) :
    torusPoints F K a (affinePointsTarget a.scTorus.toGrp
      (CommGroupScheme.groupHom a.scToTorus) R x) =
    coverPoints F K a (scTorusPoints F K a x) := by
  have e : a.scInclusion ≫ a.covering ≫ a.derivedInclusion =
      CommGroupScheme.groupHom a.scToTorus ≫ a.inclusion :=
    subgroupIntersection_condition (a.covering ≫ a.derivedInclusion) a.inclusion
  simp only [torusPoints, coverPoints, scTorusPoints, affinePointsTarget_apply, Category.assoc]
  exact congrArg (fun f : a.scTorus.toGrp ⟶ G => x ≫ f.hom.hom) e.symm

/-- Passage to `T` sends the Langlands–Shelstad cocycle to the left cocycle
of the inverse image of the conjugator in `G(K)`. -/
theorem IsInvariantClass.toTorus {γG : affinePoints G A} {γT : affinePoints a.torus.toGrp A}
    {c : TorusH1 F K a.scTorus} (hc : IsInvariantClass F K a γG γT c) :
    IsTorusTransporterClass F K a.inclusion γG γT (torusH1Map F K a.scToTorus c) := by
  obtain ⟨z, hz, ⟨h, hh, hσ⟩, rfl⟩ := hc
  let f := affinePointsTarget a.scTorus.toGrp (CommGroupScheme.groupHom a.scToTorus) R
  let w := mapCocycle f (points_smul F K _) z
  refine ⟨(coverPoints F K a h)⁻¹, ?_, w, hz.comp f, rfl, fun σ => ?_⟩
  · change _ * torusPoints F K a _ * _ = _
    rw [← hh, inv_inv, ← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]
  · change torusPoints F K a (f (z.val σ)) = _
    rw [scTorusPoints_square, hσ, map_mul, map_inv, inv_inv, smul_inv', points_smul]

/-- If the torus is the full geometric centralizer of the base point,
every transporter gives the same cohomology class. -/
theorem IsTorusTransporterClass.unique {γG : affinePoints G A} {γT : affinePoints T.toGrp A}
    {c c' : TorusH1 F K T} (hc : IsTorusTransporterClass F K i γG γT c)
    (hc' : IsTorusTransporterClass F K i γG γT c') (hi : Function.Injective (j))
    (hcent : ∀ g : affinePoints G R, Commute g (j (GaloisPoint.extend F K T.toGrp γT)) →
      ∃ t, j t = g) : c = c' := by
  obtain ⟨g, hg, z, -, hz, hσ⟩ := hc
  obtain ⟨g', hg', z', -, hz', hσ'⟩ := hc'
  obtain ⟨t, ht⟩ := hcent (g⁻¹ * g') (by
    show g⁻¹ * g' * _ = _ * (g⁻¹ * g')
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp hg', ← hg]
    group)
  apply Subtype.ext
  rw [← hz, ← hz']
  refine Quotient.sound ⟨t, fun σ => hi ?_⟩
  rw [hσ', map_mul, map_mul, map_inv, points_smul, hσ, ht, mul_inv_rev, inv_inv,
    smul_mul', smul_inv']
  group

end Langlands.Endoscopy.TransferFactor
