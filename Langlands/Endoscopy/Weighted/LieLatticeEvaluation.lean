import Langlands.Endoscopy.Weighted.LieCentralizerChart
import Langlands.Endoscopy.Weighted.LieMatchingInertia

/-! # Evaluation of cocharacters on splitting field units -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open ClassFieldTheory.Local Multiplicative LieTorusTwist LieLatticePoints
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Nonstandard ConnectedCentreDatum
open Ramification.Local StableOrbit
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u i j

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]

namespace LieLatticePoints

variable {M : Type*} [AddCommGroup M] (ρ : Representation ℤ (E ≃ₐ[F] E) M)

/-- Evaluate an integral functional on each character and raise the extended
unit to the resulting power. -/
def evaluate (K : Type u) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    unitsRepresentation F E →+ Module.Dual ℤ M →+ Additive (LieLatticePoints (galoisMap F E K) K ρ) where
  toFun z :=
    { toFun b := Additive.ofMul ((coords _ _ ρ).symm
        (b.smulRight (Additive.ofMul (Units.map (algebraMap E K).toMonoidHom
          (Additive.toMul (show Additive Eˣ from z))))).toAddMonoidHom.toMultiplicativeLeft)
      map_zero' := by
        apply Additive.toMul.injective
        apply (coords _ _ ρ).injective
        apply MonoidHom.ext
        intro x
        change _ ^ (0 : ℤ) = (1 : Kˣ)
        exact zpow_zero _
      map_add' b c := by
        apply Additive.toMul.injective
        apply (coords _ _ ρ).injective
        apply MonoidHom.ext
        intro x
        exact zpow_add (Units.map (algebraMap E K).toMonoidHom
          (Additive.toMul (show Additive Eˣ from z))) (b x.toAdd) (c x.toAdd) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro b
    apply Additive.toMul.injective
    apply (coords _ _ ρ).injective
    apply MonoidHom.ext
    intro x
    change (Units.map (algebraMap E K).toMonoidHom 1) ^ (b x.toAdd) = (1 : Kˣ)
    rw [map_one, one_zpow]
  map_add' z w := by
    apply AddMonoidHom.ext
    intro b
    apply Additive.toMul.injective
    apply (coords _ _ ρ).injective
    apply MonoidHom.ext
    intro x
    let f := Units.map (algebraMap E K).toMonoidHom
    let a := Additive.toMul (show Additive Eˣ from z)
    let c := Additive.toMul (show Additive Eˣ from w)
    change (f (a * c)) ^ (b x.toAdd) = (f a) ^ (b x.toAdd) * (f c) ^ (b x.toAdd)
    rw [map_mul, mul_zpow]

theorem coords_evaluate (z : unitsRepresentation F E) (b : Module.Dual ℤ M) (x : M) :
    coords (galoisMap F E K) K ρ (evaluate ρ K z b).toMul (ofAdd x) =
      (Units.map (algebraMap E K).toMonoidHom (Additive.toMul (show Additive Eˣ from z))) ^ b x := rfl

theorem evaluate_smul (τ : K ≃ₐ[F] K) (z : unitsRepresentation F E) (b : Module.Dual ℤ M) :
    τ • (evaluate ρ K z b).toMul = (evaluate ρ K
      ((unitsRepresentation F E).ρ (τ.restrictNormal E) z)
      ((ρ (τ.restrictNormal E)⁻¹).dualMap b)).toMul := by
  apply (coords (galoisMap F E K) K ρ).injective
  apply MonoidHom.ext
  intro x
  obtain ⟨x, rfl⟩ := ofAdd.surjective x
  rw [coords_smul, coords_evaluate, coords_evaluate]
  let a := Additive.toMul (show Additive Eˣ from z)
  let f := Units.map (algebraMap E K).toMonoidHom
  have h : τ • f a = f (Units.map (τ.restrictNormal E).toMonoidHom a) := by
    apply Units.ext
    exact (τ.restrictNormal_commutes E a.val).symm
  change (MulDistribMulAction.toMulEquiv Kˣ τ) (f a ^ b (ρ (τ.restrictNormal E)⁻¹ x)) =
    f (Units.map (τ.restrictNormal E).toMonoidHom a) ^ b (ρ (τ.restrictNormal E)⁻¹ x)
  rw [map_zpow, ← h]
  rfl

end LieLatticePoints

namespace LieTorusTwist

variable {D : BasedDatum.{i,j,j}} (A : LieTorusTwist D (E ≃ₐ[F] E))

/-- Both actions have the same effect on the quotient point. -/
theorem quotient_evaluate (K : Type u) [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] (z : unitsRepresentation F E) (g : E ≃ₐ[F] E) (b : Y D) :
    A.pinned.quotient (galoisMap F E K) K (evaluate A.pinned.chars K z (A.pinned.cochars g b)).toMul =
      A.quotient (galoisMap F E K) K (evaluate A.chars K z (A.cochars g b)).toMul := by
  apply MonoidHom.ext
  intro q
  change coords (galoisMap F E K) K A.pinned.chars
      (evaluate A.pinned.chars K z (A.pinned.cochars g b)).toMul (ofAdd (quotientChars D q.toAdd)) =
    coords (galoisMap F E K) K A.chars
      (evaluate A.chars K z (A.cochars g b)).toMul (ofAdd (quotientChars D q.toAdd))
  rw [coords_evaluate, coords_evaluate]
  exact congrArg (fun n : ℤ =>
    (Units.map (algebraMap E K).toMonoidHom (Additive.toMul (show Additive Eˣ from z))) ^ n)
      (DFunLike.congr_fun (A.quotient_cochars g b).symm q.toAdd)

/-- On embedded cocharacters this is actual evaluation in the original
torus followed by extension of points and inclusion in the larger torus. -/
theorem evaluate_embed (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hK : IsSplitTorus (baseChanged F K T).toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (ident : D.Y ≃+ latticeRepresentation F E T)
    (z : unitsRepresentation F E) (y : D.Y) :
    (evaluate A.chars K z (embed D y)).toMul =
      A.incl (galoisMap F E K) K (A.chart T hK (extendIdentification T hE ident K)
        (GaloisPoint.relativeExtend F E K T.toGrp
          (coefficientEvaluation F E T (z ⊗ₜ[IntegerScalars.{u}] ident y)).toMul)) := by
  apply (coords (galoisMap F E K) K A.chars).injective
  apply MonoidHom.ext
  intro x
  obtain ⟨x, rfl⟩ := ofAdd.surjective x
  rw [coords_evaluate, incl_coords]
  exact (A.chart_extend_tmul T hK hE ident z y (restrict D x)).symm

end LieTorusTwist

section

open StarActionFiniteStage in
omit [IsGalois F E] in
theorem lieSplitOver (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (K : Type u) [Field K] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] : IsSplitTorus (baseChanged F K T).toGrp :=
  IsSplitTorus.of_iso (groupTowerIsoOf (algebraBaseMap F E) (algebraBaseMap E K)
    (algebraBaseMap F K) Lie.algebraBaseMap_tower T.toGrp) (hE.baseChange (algebraBaseMap E K))

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))
  {D : BasedDatum.{i,j,j}} (A : LieTorusTwist D (E ≃ₐ[F] E))
  {S : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type*} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  (d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K)))
  (hc : Subgroup.center S ≤ isotropy S x)

/-- The split centralizer lattice and the pinned torus in the same root
coordinates. The identifications agree on the centre. -/
structure LieMatchingChart where
  split : IsSplitTorus (baseChanged F E T).toGrp
  ident : D.Y ≃+ latticeRepresentation F E T
  transport : ∀ g y, ident (A.original g y) = (latticeRepresentation F E T).ρ g (ident y)
  pin : LieLatticePoints (galoisMap F E K) K A.pinned.weights →* S
  equivariant : ∀ (τ : K ≃ₐ[F] K) a, pin (τ • a) = τ • pin a
  agree : ∀ a, (∀ q : Q D, coords (galoisMap F E K) K A.pinned.weights a (ofAdd q.val) = 1) →
    ∃ h : pin a ∈ Subgroup.center S, coords (galoisMap F E K) K A.weights
      (A.chart T (lieSplitOver T split K) (extendIdentification T split ident K)
        (d.e ⟨pin a, hc h⟩)) = coords (galoisMap F E K) K A.pinned.weights a

namespace LieMatchingChart

variable {T A d hc} [IsAlgClosed K] (C : LieMatchingChart T A d hc)

/-- Auxiliary tori from the centralizer and pinned identifications. -/
def tori :=
  A.auxiliaryTori (galoisMap F E K) K d hc C.pin C.equivariant
    (A.chart T (lieSplitOver T C.split K) (extendIdentification T C.split C.ident K))
    (A.chart_extend_smul T (lieSplitOver T C.split K) C.split C.ident C.transport) C.agree

variable [ValuativeRel F] [TopologicalSpace F] (O : LocalField.TopologicalData F E)
  (hpin : ∀ g : inertia O F, A.pin g.val = 1)

/-- The inertia data with both evaluations given by the same power formula. -/
def inertiaData : LieInertiaData O T D C.tori where
  identify := C.ident
  original := A.original
  pinned := A.pinned.cochars
  twisted := A.cochars
  unramified g := A.pinned_fixed (hpin g)
  transport := C.transport
  intertwine := A.intertwine
  pinEval := evaluate A.pinned.chars K
  twistEval := evaluate A.chars K
  pinGalois := evaluate_smul A.pinned.chars
  twistGalois := evaluate_smul A.chars
  quotient := A.quotient_evaluate K
  evaluate z y := congrArg Additive.ofMul
    (A.evaluate_embed T (lieSplitOver T C.split K) C.split C.ident z y)

/-- The Weyl and centre conditions follow from the pinned inertia action. -/
theorem matching : LieMatchingInertia O T D C.tori (C.inertiaData O hpin) where
  weyl g := by
    obtain ⟨w, hw⟩ := A.inertia_weyl (hpin g)
    refine ⟨w, fun y => ?_⟩
    exact (C.transport g.val⁻¹ y).symm.trans (congrArg C.ident (hw y))
  central g := A.central_fixed (hpin g)

end LieMatchingChart
end

end Langlands.Endoscopy.Weighted
