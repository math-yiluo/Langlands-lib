import Langlands.Geometry.Building.MoyPrasadInstability.ResidueWeights
import Langlands.Geometry.Building.MoyPrasadInstability.WeightSupport
import Langlands.Geometry.Building.MoyPrasadInstability.LaurentOrbit
import Langlands.GroupScheme.Dynamic.CocharacterWeightCriterion
import Langlands.GroupScheme.SplitExistence.LieWeights
import Langlands.GroupScheme.MatrixRepresentation.IntertwinerTransport

/-! # A positive cocharacter contracts the projected reduction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.IntegralModel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {M N : IntegralModel R K G} [LocallyOfFiniteType N.group.X.hom]

local notation "k" => IsLocalRing.ResidueField R

private local instance : IsAffine M.specialFibre.X.left :=
  isAffine_of_isAffineHom M.specialFibre.X.hom

/-- The Laurent coefficient of the action on the projected reduction is
the projected reduction of the corresponding integral weight coefficient. -/
theorem projected_lieReduction_laurent_coefficient
    (a : AutomorphicAction M.group N.group)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) (X : N.LieModule)
    {d : ℕ} (c : Lie.FiniteCoordinates N.specialFibre d) {V : Submodule k (Fin d → k)}
    (q : MatrixRepresentation.QuotientRepresentation
      ((a.baseChange (residueBaseMap R)).finiteRepresentation c) V)
    (B : Type u) [CommRing B] [Algebra k B] (i : Fin q.dimension) (j : ℤ) :
    let A := LaurentPolynomial B
    letI : Algebra k A := ((algebraMap B A).comp (algebraMap k B)).toAlgebra
    let t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A :=
      Dynamic.CocharacterWeights.laurentGmPoint B
    let g := t ≫ (Dynamic.baseChangeCocharacter (residueBaseMap R) χ).hom.hom
    (q.representation.affineAction (CommAlgCat.of (CommRingCat.of k) A) g
        (fun i => algebraMap k A ((q.projection *ᵥ N.lieCoordinateReduction c X) i)) i :
          LaurentPolynomial B).coeff j =
      algebraMap k B ((q.projection *ᵥ N.lieCoordinateReduction c
        (a.cocharacterCoefficients χ X (fun _ => j))) i) := by
  let A := LaurentPolynomial B
  let : Algebra k A := ((algebraMap B A).comp (algebraMap k B)).toAlgebra
  let C := CommAlgCat.of (CommRingCat.of k) A
  let t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A :=
    Dynamic.CocharacterWeights.laurentGmPoint B
  let g := t ≫ (Dynamic.baseChangeCocharacter (residueBaseMap R) χ).hom.hom
  let v : Additive (lieKernel N.group R) →+ (Fin q.dimension → A) :=
    { toFun := fun Y i => algebraMap k A ((q.projection *ᵥ N.lieCoordinateReduction c Y) i)
      map_zero' := by
        funext i
        rw [(N.lieCoordinateReduction c).map_zero, Matrix.mulVec_zero, Pi.zero_apply, map_zero]
        rfl
      map_add' := by
        intro Y Z
        funext i
        rw [(N.lieCoordinateReduction c).map_add, Matrix.mulVec_add, Pi.add_apply, map_add]
        rfl }
  let matrix : Matrix (Fin q.dimension) (Fin q.dimension) A := q.representation.affineMatrix C g
  let act : (Fin q.dimension → A) →+ (Fin q.dimension → A) := matrix.mulVecLin.toAddMonoidHom
  let w := a.cocharacterCoefficients χ X
  have hsum : ∑ m ∈ w.support, w m = X := a.cocharacterCoefficients_sum χ X
  have htrans (Y : N.LieModule) (n : ℤ)
      (hY : Y ∈ a.lieWeightSpace χ (Gm.powerHom (Spec (CommRingCat.of R)) n)) :
      act (v Y) = (LaurentPolynomial.T n : A) • v Y := by
    have h := projected_lieReduction_cocharacter_weight a χ n Y hY c q A t
    have hvalue : (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of k)) n) t : A) =
        LaurentPolynomial.T n := by
      have hpoint : Gm.affinePointsEquiv ((algSpec (CommRingCat.of k)).obj (op C)).hom t =
          Gm.relativeCoordUnit B :=
        Dynamic.CocharacterWeights.affinePointsEquiv_laurentGmPoint B
      rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
      exact (congrArg (fun u : Aˣ => (u ^ n).val) hpoint).trans
        (Gm.relativeCoordUnit_zpow_val B n)
    rw [hvalue] at h
    exact h
  let m₀ : PUnit.{u + 1} → ℤ := fun _ => j
  change (act (v X) i).coeff j = algebraMap k B ((q.projection *ᵥ
    N.lieCoordinateReduction c (w m₀)) i)
  have hsum' : act (v X) = ∑ m ∈ w.support, act (v (w m)) := by
    rw [← hsum, map_sum v, map_sum act]
  rw [hsum', Finset.sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm (m : PUnit.{u + 1} → ℤ) :
      (act (v (w m)) i).coeff j =
        if m = m₀ then algebraMap k B ((q.projection *ᵥ N.lieCoordinateReduction c (w m)) i)
        else 0 := by
    have ht : (fun _ : PUnit.{u + 1} => m PUnit.unit) = m := funext fun v => by cases v; rfl
    have hmem := a.cocharacterCoefficients_mem χ X (m PUnit.unit)
    rw [ht] at hmem
    rw [htrans (w m) (m PUnit.unit) hmem, Pi.smul_apply, smul_eq_mul]
    change (LaurentPolynomial.T (m PUnit.unit) *
      LaurentPolynomial.C (algebraMap k B ((q.projection *ᵥ N.lieCoordinateReduction c (w m)) i))).coeff
        j = _
    rw [mul_comm, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    have hj : m PUnit.unit = j ↔ m = m₀ := by
      constructor
      · intro h
        ext v
        cases v
        exact h
      · intro h
        exact congrFun h PUnit.unit
    simp only [Finsupp.single_apply, hj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hn
    rw [Finsupp.notMem_support_iff.mp hn, (N.lieCoordinateReduction c).map_zero,
      Matrix.mulVec_zero, Pi.zero_apply, map_zero]

/-- Pure positive integral differential weights give an orbit curve through
zero for the projected reduction under any representation descending the grade action. -/
theorem zero_mem_closure_projected_lieReduction_of_positive_weights
    (a : AutomorphicAction M.group N.group)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) (X : N.LieModule)
    (hX : ∀ m : PUnit.{u + 1} → ℤ, m PUnit.unit ≤ 0 → a.cocharacterCoefficients χ X m = 0)
    {d : ℕ} (c : Lie.FiniteCoordinates N.specialFibre d) {V : Submodule k (Fin d → k)}
    (q : MatrixRepresentation.QuotientRepresentation
      ((a.baseChange (residueBaseMap R)).finiteRepresentation c) V)
    {H : GroupScheme (Spec (CommRingCat.of k))} (φ : M.specialFibre ⟶ H)
    (ρ : MatrixRepresentation H (Fin q.dimension)) (hρ : ρ.restrict φ = q.representation) :
    let B := AlgebraicClosure k
    let v := q.projection *ᵥ N.lieCoordinateReduction c X
    let v' := MatrixRepresentation.constantCoefficientPoint
      (R := CommRingCat.of B) (fun i => algebraMap k B (v i))
    let z := MatrixRepresentation.constantCoefficientPoint
      (R := CommRingCat.of B) (0 : Fin q.dimension → B)
    z.left (IsLocalRing.closedPoint B) ∈
      closure ((ρ.baseChange (Spec.algebraMap k B)).schemeAction.orbit v') := by
  let B := AlgebraicClosure k
  let A := LaurentPolynomial B
  let : Algebra k A := ((algebraMap B A).comp (algebraMap k B)).toAlgebra
  let : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq' rfl
  let C := CommAlgCat.of (CommRingCat.of k) A
  let t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A :=
    Dynamic.CocharacterWeights.laurentGmPoint B
  let g := t ≫ (Dynamic.baseChangeCocharacter (residueBaseMap R) χ).hom.hom
  let g' := (Lie.affineBaseChangeEquiv k B H A).symm (g ≫ φ.hom.hom)
  refine MatrixRepresentation.zero_mem_closure_orbit_of_laurent_coefficients
    (ρ.baseChange (Spec.algebraMap k B))
    (fun i => algebraMap k B ((q.projection *ᵥ N.lieCoordinateReduction c X) i)) g' ?_
  intro i j hj
  have ha :
      ((ρ.baseChange (Spec.algebraMap k B)).affineMatrix
        (CommAlgCat.of (CommRingCat.of B) A) g' :
          Matrix (Fin q.dimension) (Fin q.dimension) A) =
        q.representation.affineMatrix C g := by
    rw [MatrixRepresentation.affineMatrix_baseChange_fintype]
    have hg' : Lie.affineBaseChangeEquiv k B H A g' = g ≫ φ.hom.hom :=
      MulEquiv.apply_symm_apply _ _
    rw [hg']
    change (ρ.affineMatrix C (g ≫ φ.hom.hom) : Matrix (Fin q.dimension) (Fin q.dimension) A) =
      q.representation.affineMatrix C g
    rw [← MatrixRepresentation.affineMatrix_restrict ρ φ C g, hρ]
  rw [MatrixRepresentation.affineAction_apply, ha]
  change (q.representation.affineAction C g (fun i => algebraMap k A
    ((q.projection *ᵥ N.lieCoordinateReduction c X) i)) i : LaurentPolynomial B).coeff j = 0
  rw [projected_lieReduction_laurent_coefficient a χ X c q B i j, hX (fun _ => j) hj,
    (N.lieCoordinateReduction c).map_zero, Matrix.mulVec_zero, Pi.zero_apply, map_zero]

end Langlands.GroupScheme.IntegralModel
