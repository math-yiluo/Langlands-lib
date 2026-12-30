import Langlands.Endoscopy.Classification.AubertFactorData
import Langlands.Endoscopy.Classification.AubertCoordinates
import Langlands.Endoscopy.Classification.LocalIndex

/-! # Principal orbital rows in the two index conventions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer Langlands.GroupScheme HarmonicAnalysis PrincipalCuts
open scoped PointInstances
universe u v w i g r o a b

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable E}
    {N : NormData α (Iso.refl T)}

namespace PrincipalCuts.Rational.MatchingData
variable (M : MatchingData N P S) (c : ℂˣ)

omit [CharZero F] in
private theorem extend_mul (δ : Regular (Iso.refl T)) (z : rationalPoints G) :
    N.extend E (fun x => c * M.factors.Δ x) δ z = (c : ℂ) * N.extend E M.factors.Δ δ z := by
  unfold NormData.extend
  split <;> simp

/-- A common change of scalar preserves the relative factor and the covariance law. -/
def scaledFactors : Factors N P S where
  relative := M.factors.relative
  Δ x := c * M.factors.Δ x
  ratio x y := by
    rw [← M.factors.ratio x y, mul_inv_rev]
    rw [← mul_assoc, mul_assoc c, mul_comm c, mul_assoc, mul_inv_cancel, mul_one]
  law δ ε z h g p := by
    rw [extend_mul, extend_mul, M.factors.law δ ε z h g p]
    ring

/-- Use the rational representatives associated with the adjusted factors. -/
def scaled : MatchingData N P S :=
  ofFactors (M.scaledFactors c) M.compatible M.trivial M.ordinary

theorem matches_scaled (f : SchwartzBruhat (rationalPoints G))
    (t : SchwartzBruhat (rationalPoints T)) :
    (M.scaled c).Matches f t ↔ M.Matches f ((c : ℂ)⁻¹ • t) := by
  rw [M.matches_iff (M.scaled c).reps]
  refine forall_congr' fun δ => ?_
  have sm : test M.ordinary ((c : ℂ)⁻¹ • t) = (c : ℂ)⁻¹ • test M.ordinary t := rfl
  change (S.tests M.targetConverges).orbital δ.val (test M.ordinary t) =
    ((M.scaledFactors c).matching M.sourceConverges M.targetConverges (M.scaled c).reps).row δ f ↔ _
  have hi (a b : ℂ) : (c : ℂ)⁻¹ * a = b ↔ a = (c : ℂ) * b := by
    rw [← mul_right_inj' c.ne_zero, mul_inv_cancel_left₀ c.ne_zero]
  erw [sm, map_smul, smul_eq_mul, hi,
    Factors.row_apply, Factors.row_apply, mul_left_comm (c : ℂ), Finset.mul_sum _ _ (c : ℂ)]
  refine iff_of_eq (congrArg (fun a => _ = N.twistRoot * a) (Finset.sum_congr rfl ?_))
  intro p _
  simp only [scaledFactors, extend_mul, mul_assoc]

end PrincipalCuts.Rational.MatchingData

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K}

def correctionUnit (B : PacketTable.{u,v,w,i,g,r,o} K) (H : B.C.G) : ℂˣ :=
  Units.mk0 (B.correction H) (by unfold correction; split <;> norm_num)

theorem Transfers.UsesMatchingData.row {M : Rational.MatchingData N P S}
    {C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist}
    {J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1}
    (h : D.UsesMatchingData x M C J) :
    D.row.UsesMatchingData x (M.scaled (B.correctionUnit (B.P x).group)) C J := by
  intro f t
  rw [Rational.MatchingData.matches_scaled]
  exact h f (B.scale _ (B.correction (B.P x).group)⁻¹ t)

end PacketTable
end Langlands.Endoscopy.Classification
