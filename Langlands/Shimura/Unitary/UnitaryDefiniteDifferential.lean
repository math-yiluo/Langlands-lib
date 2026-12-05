import Langlands.Representation.Archimedean.ComplexSphericalLieGroup
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Invariant subspaces for a definite unitary group and its differential -/

noncomputable section

open Langlands.Archimedean
open scoped Matrix

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

set_option hygiene false in
local notation "B" => Matrix (Fin n) (Fin n) ℂ
set_option hygiene false in
local notation "D" => (compactInvolution n).unitary

/-- Regard a unitary matrix as a unitary point of the one-coordinate Harris model. -/
def definiteUnitaryMatrixHom : Matrix.unitaryGroup (Fin n) ℂ →* D where
  toFun k :=
    ⟨Units.map (Pi.constRingHom Unit B).toMonoidHom (Unitary.toUnits k), by
      rw [AlgebraInvolution.mem_unitary_iff]
      funext j
      change (k : B) * signatureAdjoint n n (k : B) = 1
      rw [signatureAdjoint_self_apply]
      exact (Unitary.mem_iff.mp k.property).2⟩
  map_one' := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

private theorem matrixOf_mem_unitaryGroup (u : D) :
    matrixOf (u : ComplexGroup n) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have h := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp u.property) ()
  apply Matrix.mem_unitaryGroup_iff.mpr
  change matrixOf (u : ComplexGroup n) *
    signatureAdjoint n n (matrixOf (u : ComplexGroup n)) = 1 at h
  rwa [signatureAdjoint_self_apply] at h

private theorem isUnitaryTangent_definiteSkewExp {Y : B} (hY : star Y = -Y) :
    IsUnitaryTangent (compactInvolution n)
      (fun t : ℝ => definiteUnitaryMatrixHom (skewExp (t • Y) (star_real_smul_of_skew hY t)))
      (fun _ => Y) :=
  ⟨(congrArg definiteUnitaryMatrixHom (skewExp_zero_smul hY)).trans (map_one _),
    fun a b => hasDerivAt_skewExp_entry hY a b⟩

/-- The skew-Hermitian matrices span the complex Lie algebra of the definite group. -/
private theorem definiteLie_induction {p : HarrisUnitaryLieAlgebra n Unit → Prop}
    (hskew : ∀ Y : B, star Y = -Y → p (HarrisUnitaryLieAlgebra.mk fun _ => Y))
    (hadd : ∀ X Y, p X → p Y → p (X + Y))
    (hsmul : ∀ (c : ℂ) X, p X → p (c • X)) (X : HarrisUnitaryLieAlgebra n Unit) :
    p X := by
  let A := X.matrices ()
  let Y := A - star A
  let Z := Complex.I • (A + star A)
  have hY : star Y = -Y := by simp only [Y, star_sub, star_star, neg_sub]
  have hZ : star Z = -Z := by
    rw [show star Z = star Complex.I • (star A + A) by simp only [Z, star_smul, star_add, star_star],
      Complex.star_def, Complex.conj_I, neg_smul, add_comm (star A) A]
  have hI : (-Complex.I / 2) * Complex.I = (1 / 2 : ℂ) := by
    rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]
  have hX : X = (1 / 2 : ℂ) • HarrisUnitaryLieAlgebra.mk (fun _ => Y) +
      (-Complex.I / 2) • HarrisUnitaryLieAlgebra.mk (fun _ => Z) := by
    apply HarrisUnitaryLieAlgebra.ext
    funext j
    cases j
    change A = (1 / 2 : ℂ) • (A - star A) + (-Complex.I / 2) • (Complex.I • (A + star A))
    rw [smul_smul, hI, ← smul_add, show A - star A + (A + star A) = (2 : ℂ) • A by
      rw [two_smul]
      abel, smul_smul]
    norm_num
  rw [hX]
  exact hadd _ _ (hsmul _ _ (hskew Y hY)) (hsmul _ _ (hskew Z hZ))

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ D W} {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- A subspace invariant under a definite unitary group is invariant under its differential. -/
theorem IsUnitaryDifferential.lie_mem (hξ : IsUnitaryDifferential (compactInvolution n) ρ ξ)
    {U : Submodule ℂ W} (hU : ∀ u : D, ∀ w ∈ U, ρ u w ∈ U)
    (X : HarrisUnitaryLieAlgebra n Unit) {w : W} (hw : w ∈ U) :
    ξ X w ∈ U := by
  refine definiteLie_induction (p := fun X => ξ X w ∈ U) ?_ ?_ ?_ X
  · intro Y hY
    by_contra h
    obtain ⟨ℓ, hℓ0, hℓ1⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[ℂ] ℂ) h 1
    let γ : ℝ → D := fun t => definiteUnitaryMatrixHom (skewExp (t • Y) (star_real_smul_of_skew hY t))
    have hd := hξ γ _ (isUnitaryTangent_definiteSkewExp hY) w ℓ
    have hzero : (fun t => ℓ (ρ (γ t) w)) = fun _ => 0 := by
      funext t
      exact LinearMap.congr_fun hℓ0 ⟨_, hU (γ t) w hw⟩
    rw [hzero] at hd
    exact one_ne_zero (hℓ1.symm.trans (hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))))
  · intro X Y hX hY
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem hX hY
  · intro c X hX
    rw [map_smul, LinearMap.smul_apply]
    exact U.smul_mem c hX

/-- A finite-dimensional subspace invariant under the differential is invariant under the
definite unitary group. Along each skew-Hermitian exponential, the matrix coefficients of
a functional vanishing on the subspace satisfy a homogeneous linear differential equation. -/
theorem IsUnitaryDifferential.group_mem (hξ : IsUnitaryDifferential (compactInvolution n) ρ ξ)
    {U : Submodule ℂ W} [FiniteDimensional ℂ U]
    (hU : ∀ X : HarrisUnitaryLieAlgebra n Unit, ∀ w ∈ U, ξ X w ∈ U)
    (u : D) {w : W} (hw : w ∈ U) :
    ρ u w ∈ U := by
  obtain ⟨Y, hY, hexp⟩ := ComplexSphericalLieGroup.exists_skew_exp_eq
    (matrixOf (u : ComplexGroup n)) (matrixOf_mem_unitaryGroup u)
  let X := HarrisUnitaryLieAlgebra.mk (fun _ : Unit => Y)
  let γ : ℝ → D := fun t => definiteUnitaryMatrixHom (skewExp (t • Y) (star_real_smul_of_skew hY t))
  have hγ := isUnitaryTangent_definiteSkewExp hY
  have hγ1 : γ 1 = u := by
    apply Subtype.ext
    apply Units.ext
    funext j
    cases j
    change NormedSpace.exp ((1 : ℝ) • Y) = matrixOf (u : ComplexGroup n)
    rwa [one_smul]
  by_contra h
  obtain ⟨ℓ, hℓ0, hℓ1⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[ℂ] ℂ) h 1
  let b := Module.finBasis ℂ U
  let F : Module.End ℂ U := (ξ X).restrict (hU X)
  let A := LinearMap.toMatrix b b F
  let r (t : ℝ) (j : Fin (Module.finrank ℂ U)) := ℓ (ρ (γ t) (b j : W))
  have hsum (t : ℝ) (j : Fin (Module.finrank ℂ U)) :
      ℓ (ρ (γ t) (ξ X (b j : W))) = (r t ᵥ* A) j := by
    have hb : ∑ i, A i j • b i = F (b j) := by
      simpa only [A, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using b.sum_repr (F (b j))
    change ℓ (ρ (γ t) (U.subtype (F (b j)))) = _
    rw [← hb, map_sum, map_sum, map_sum, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul, r, mul_comm, Submodule.subtype_apply]
  have hr : r = 0 := ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul (A := A)
    (fun t => hasDerivAt_pi.mpr fun j => by
      rw [← hsum]
      exact ComplexSphericalLieGroup.hasDerivAt_shift (ρ.comp definiteUnitaryMatrixHom) hY (ξ X)
        (fun v f => hξ γ _ hγ v f) ℓ (b j : W) t)
    (funext fun j => by
      change ℓ (ρ (γ 0) (b j : W)) = 0
      rw [show γ 0 = 1 from hγ.1, map_one, Module.End.one_apply]
      exact LinearMap.congr_fun hℓ0 (b j))
  have hlinear : ℓ.comp ((ρ (γ 1)).comp U.subtype) = 0 := by
    apply b.ext
    intro j
    change r 1 j = 0
    rw [hr]
    rfl
  have hz : ℓ (ρ u w) = 0 := by
    rw [← hγ1]
    exact LinearMap.congr_fun hlinear ⟨w, hw⟩
  exact one_ne_zero (hℓ1.symm.trans hz)

end Langlands.Shimura.ClozelRealPlace
