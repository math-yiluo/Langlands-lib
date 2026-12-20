import Langlands.Endoscopy.Weighted.OrbitCosets
import Langlands.Endoscopy.Weighted.SemisimpleLieOrbit
import Langlands.GroupScheme.Adjoint.CenterQuotientLinearAlgebra
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.SemisimplePrimePowerReplacement

/-! # Compactly supported cosets for all local Lie families -/

noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open scoped ValuativeRel CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Weighted
open GroupScheme MulAction StableOrbit LocalDuality Nonstandard
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

section Descent

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M T : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom M.X.hom] [IsAffineHom T.X.hom]

private theorem semisimple_of_conjugate {n : ℕ} {a b : Matrix (Fin n) (Fin n) K}
    (m : GL (Fin n) K)
    (he : a = (m : Matrix (Fin n) (Fin n) K) * b * (↑m⁻¹ : Matrix (Fin n) (Fin n) K))
    (ha : Lie.IsGeometricallySemisimpleMatrix a) :
    Lie.IsGeometricallySemisimpleMatrix b := by
  apply Lie.isGeometricallySemisimpleMatrix_of_separable_aeval_eq_zero b
    (SeparableSlice.separable_minpoly ha)
  have h : aeval ((m : Matrix (Fin n) (Fin n) K) * b *
      (↑m⁻¹ : Matrix (Fin n) (Fin n) K)) (minpoly K a) = 0 := by
    rw [← he]
    exact minpoly.aeval K a
  rw [CenterQuotient.aeval_units_conj] at h
  apply m.isUnit.mul_left_cancel
  apply (m⁻¹).isUnit.mul_right_cancel
  rw [mul_zero, zero_mul]
  exact h

theorem GeometricLie.semisimple_of_toral (j : T ⟶ M)
    (ht : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (x : RationalLie.Space M) (g : GeometricLie.Points K M)
    (z : lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj T) K)
    (hg : adjoint M K g (GeometricLie.extend K M x).val =
      Lie.targetMapLinear j K (Lie.kernelBaseChangeLinearEquiv F K T K (Additive.ofMul z))) :
    Lie.IsSemisimpleElement M x.toMul := by
  intro n ρ
  let y := (GeometricLie.extend K M x).val
  let a := ρ.tangentMatrix K (adjoint M K g y).toMul
  have ha : Lie.IsGeometricallySemisimpleMatrix a := by
    dsimp only [a, y]
    rw [hg]
    have h := Lie.isSemisimpleElement_of_isSplitTorus ht z n
      ((ρ.restrict j).baseChange (algebraBaseMap F K))
    rw [MatrixRepresentation.tangentMatrix_baseChange, MatrixRepresentation.tangentMatrix_restrict]
      at h
    exact h
  have hb : Lie.IsGeometricallySemisimpleMatrix (ρ.tangentMatrix K y.toMul) :=
    semisimple_of_conjugate (ρ.affineMatrix (.of (CommRingCat.of F) K) g)
      (ρ.tangentMatrix_conjugation K g y.toMul) ha
  change Lie.IsGeometricallySemisimpleMatrix
    (ρ.tangentMatrix K (lieKernelMap M (Algebra.ofId F K) x.toMul)) at hb
  rw [MatrixRepresentation.tangentMatrix_naturality] at hb
  apply Lie.isGeometricallySemisimpleMatrix_of_separable_aeval_eq_zero _ _
    (minpoly.aeval F (ρ.tangentMatrix F x.toMul))
  rw [← separable_map (algebraMap F K), SeparableSlice.minpoly_map]
  exact SeparableSlice.separable_minpoly hb

end Descent

namespace LocalLieFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S) (c : (U.family.data b).C)

local notation "K" => SeparableClosure F

theorem semisimple_point :
    Lie.IsSemisimpleElement C.G (GeometricLie.point K C.M C.i (U.y b) (U.orbit b).A c).toMul := by
  rw [GeometricLie.point_eq]
  let t := (U.orbit b).A.repr c
  let x := GeometricLie.endpoint K C.M (U.y b) t
  change Lie.IsSemisimpleElement C.G (Lie.targetMap C.i F x.toMul)
  apply Lie.IsSemisimpleElement.map
  obtain ⟨X, hx⟩ := toralOrbit_surjective S b.val
  obtain ⟨z, _, _, _, _, _, _, _, m, hm, _⟩ := U.represents b X hx
  refine GeometricLie.semisimple_of_toral C.P.inclusion C.P.isSplitTorus x
    (m * t.val⁻¹) z.ξ ?_
  dsimp only [x]
  rw [GeometricLie.extend_endpoint]
  change (m * t.val⁻¹) • (t.val • (GeometricLie.extend K C.M (U.y b)).val) = _
  rw [mul_smul, inv_smul_smul]
  exact hm

theorem closedOrbit : U.ClosedOrbit b c :=
  RationalLie.closed_orbit_semisimple_local _ (U.semisimple_point b c)

/-- Counting data of a standard family on every rational class. -/
def normalizedCosets (hs : U.Standard) : (U.family.data b).UnitCosets c :=
  U.standardCosets b c (U.closedOrbit b c) hs

theorem normalizedCosets_normalized (hs : U.Standard) :
    (U.normalizedCosets b c hs).Normalized (U.family.measures b) :=
  U.standardCosets_normalized b c (U.closedOrbit b c) hs

end LocalLieFamily
end Langlands.Endoscopy.Weighted
