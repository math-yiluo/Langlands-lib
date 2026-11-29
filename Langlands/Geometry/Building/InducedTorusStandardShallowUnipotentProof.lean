import Langlands.Geometry.Building.InducedTorusStandardShallowUnipotentStatement
import Langlands.Geometry.Building.TorusFiltration.InducedShallowReduction
import Langlands.Geometry.Building.TorusFiltration.InducedStandardShift
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriModelAssembly
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.Unipotent.GeometricPointsProof
import Mathlib.LinearAlgebra.Matrix.CharP

/-! # Unipotence of shallow standard special fibres of induced tori: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal ValuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

namespace InducedTorusStandardShallowUnipotent

/-- A smooth affine group over an algebraically closed field of characteristic `p`
whose rational points are all killed by powers of `p` is unipotent. -/
theorem unipotent_of_pPower_points {k : Type u} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] (G : GroupScheme (Spec (CommRingCat.of k)))
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (h : ∀ x : rationalPoints G, ∃ n : ℕ, x ^ (p ^ n) = 1) : IsUnipotent G := by
  let : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  apply (perfectFieldUnipotentRationalPoints k G).2
    (isIso_of_forall_rationalPoint_factors G)
  intro n _ _ ρ g
  by_cases hn : IsEmpty n
  · let : IsEmpty n := hn
    exact ⟨1, Subsingleton.elim _ _⟩
  let : Nonempty n := not_isEmpty_iff.mp hn
  obtain ⟨m, hm⟩ := h g
  have hρ := congrArg ρ.rationalMatrix hm
  rw [map_pow, map_one] at hρ
  refine ⟨p ^ m, ?_⟩
  rw [sub_pow_char_pow_of_commute p m (Commute.one_right _), one_pow]
  apply sub_eq_zero.mpr
  exact congrArg (fun A : Matrix.GeneralLinearGroup n k => (A : Matrix n n k)) hρ

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The residue field of the maximal unramified integers has prime characteristic. -/
theorem residueChar_prime :
    Nat.Prime (ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))) := by
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (residueToFixedField F).toAlgebra
  rw [← Algebra.ringChar_eq 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F))]
  exact CharP.prime_ringChar 𝓀[F]

end InducedTorusStandardShallowUnipotent

open InducedTorusStandardShallowUnipotent

set_option maxHeartbeats 1600000 in
/-- Every smooth model realizing the standard shallow point group of an induced
torus over the maximal unramified field has unipotent special fibre. -/
theorem inducedTorusStandardShallowUnipotent :
    InducedTorusStandardShallowUnipotentStatement.{u} := by
  intro F _ _ _ _ S _ hS r M hind hr hr₁ hM hPts
  let pκ := ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let : Fact (Nat.Prime pκ) := ⟨residueChar_prime F⟩
  let : HenselianLocalRing (fixedFieldIntegers F) := (fixedFieldIntegers_strictHenselian F).2.1
  let : Smooth M.group.X.hom := hM
  obtain ⟨N, hN, hNpts, hNpow⟩ :=
    InducedTorusShallow.exists_model_reduction_pPower F S r hind hr hr₁ (p := pκ)
  have hgeo : localTorusFiltration F S hS r = localGeometricCharacterCongruence F S r :=
    localTorusFiltration_eq_geometric_of_induced F S hind hr
  have hNM : N.integralPoints = M.integralPoints := by
    rw [hNpts, hPts, hgeo]
  have hle : N.integralPoints.map (rationalPoints.map (𝟙 S.toGrp)) ≤ M.integralPoints := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hNM]
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, SetLike.mem_coe] using hx
  obtain ⟨φ⟩ := exists_hom_of_map_integralPoints_le IntegralModel.smoothHomExtension F hN rfl hle
  apply unipotent_of_pPower_points (p := pκ) M.specialFibre
  intro t
  obtain ⟨x, rfl⟩ := M.reduction_surjective hM t
  have hx : M.integralPointMap x ∈ N.integralPoints := by
    rw [hNM]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  have hφy : rationalPoints.map φ.hom y = x := by
    apply M.integralPointMap_injective
    rw [φ.integralPointMap_naturality y, hy]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨n, hn⟩ := hNpow y
  refine ⟨n, ?_⟩
  rw [← hφy, φ.reduction_naturality, ← map_pow, hn, map_one]

end Langlands.Geometry.Building
