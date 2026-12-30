import Langlands.Endoscopy.LieKernel.TorusGrowthEigenvalues
import Langlands.Endoscopy.LieKernel.CartansProof
import Langlands.Endoscopy.LieKernel.StationaryNorm
import Langlands.Endoscopy.LieKernel.OrbitDensityBoundReduction
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.MatrixRepresentation.SplitTorusCharacterDecomposition
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.Representation.Plancherel.RationalMatrixNormComparison

/-! # Logarithmic coordinates for regular stabilizers -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.TorusGrowth

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarishChandraSchwartz MatrixRepresentation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Matrix

universe u

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {n : Type} [Fintype n] [DecidableEq n]

/-- Simultaneous diagonalization of the rational matrices of a torus, over
an algebraically closed extension. -/
private theorem torus_basis {S : GroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S) (ρ : MatrixRepresentation S n)
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] :
    ∃ b : Module.Basis n K (n → K), ∀ t : rationalPoints S, ∀ i : n, ∃ a : K,
      (Matrix.GeneralLinearGroup.map (algebraMap F K) (ρ.rationalMatrix t) : Matrix n n K) *ᵥ
        b i = a • b i := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap F K))
  let T := (GroupScheme.baseChange f).obj S
  have ht : IsSplitTorus T := toriAreSplit_of_isSepClosed K T (hS.baseChange (K := K))
  let : IsAffineHom T.X.hom := ht.isAffineHom
  let σ : MatrixRepresentation T n := ρ.baseChange f
  obtain ⟨b, χ, hb⟩ := exists_characterBasis σ (iSup_characterSpace_eq_top_of_isSplitTorus ht σ)
  refine ⟨b, fun t i => ?_⟩
  let y : rationalPoints T := geometricRationalPoint (K := K) S.X t
  have hy : Matrix.GeneralLinearGroup.map (algebraMap F K) (ρ.rationalMatrix t) =
      σ.rationalMatrix y := (ρ.rationalMatrix_baseChange_geometricRationalPoint (K := K) t).symm
  rw [hy, Plancherel.rationalMatrix_eq_affineMatrix]
  exact ⟨_, characterSpace_affine (hb i) (CommAlgCat.of K K) (rationalPointEquiv K T.X y)⟩

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The regular centralizer is represented by a torus. Restrict the matrix
representation before extending the scalars. -/
private theorem regular_basis (ρ : MatrixRepresentation G n) (x : Space G) (hx : Regular G x)
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] :
    ∃ b : Module.Basis n K (n → K), ∀ t : torus G x, ∀ i : n, ∃ a : K,
      (Matrix.GeneralLinearGroup.map (algebraMap F K) (ρ.rationalMatrix t.val) : Matrix n n K) *ᵥ
        b i = a • b i := by
  obtain ⟨-, S, j, hj, hc⟩ := hx
  obtain ⟨b, hb⟩ := torus_basis hj.1 (ρ.restrict j) K
  refine ⟨b, ?_⟩
  rintro ⟨t, ht⟩ i
  dsimp only
  rw [CartansProof.torus_eq_range hc] at ht
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp ht
  rw [← hy, ← rationalMatrix_restrict]
  exact hb y i

variable [Nonempty n] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [IsAffineHom G.X.hom] in
private theorem map_height (ρ : MatrixRepresentation G n) (K : Type u) [NormedField K]
    [Algebra F K] (he : ∀ a : F, ‖algebraMap F K a‖ = LocalField.residueNormalizedAbsoluteValue F a)
    (g : rationalPoints G) :
    Real.log (glNorm (Matrix.GeneralLinearGroup.map (algebraMap F K) (ρ.rationalMatrix g))) =
      rationalHeight (F := F) ρ g := by
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  have eq (A : GL n F) :
      entryNorm (Matrix.GeneralLinearGroup.map (algebraMap F K) A : Matrix n n K) =
        entryNorm (A : Matrix n n F) := by
    unfold entryNorm
    apply Finset.sup'_congr _ rfl
    intro ij _
    exact he _
  unfold rationalHeight rationalMatrixNorm glNorm
  rw [← map_inv, eq, eq]

open scoped Stationary.Norms in
/-- Height estimates on a fixed torus. The upper bound for coordinate differences
holds after conjugation by an arbitrary rational point. -/
theorem coordinates (ρ : MatrixRepresentation G n) (x : Space G) (hx : Regular G x) :
    ∃ (C : ℝ) (l : torus G x → n → ℝ),
      (∀ t s i (k : rationalPoints G), l t i - l s i ≤
        rationalHeight (F := F) ρ (k * (s⁻¹ * t).val * k⁻¹)) ∧
      ∀ t s, (∀ i, |l t i - l s i| ≤ 1) →
        rationalHeight (F := F) ρ (s⁻¹ * t).val ≤ C := by
  let K := AlgebraicClosure F
  let : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
  let : NormedAlgebra F K := spectralNorm.normedAlgebra F K
  let : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra F
  have he (a : F) : ‖algebraMap F K a‖ = LocalField.residueNormalizedAbsoluteValue F a := by
    rw [norm_algebraMap', Stationary.Norms.field_norm]
  obtain ⟨b, hb⟩ := regular_basis ρ x hx K
  choose d hd using hb
  let A : rationalPoints G →* GL n K :=
    (Matrix.GeneralLinearGroup.map (algebraMap F K)).comp ρ.rationalMatrix
  have hA (g : rationalPoints G) : Real.log (glNorm (A g)) = rationalHeight (F := F) ρ g :=
    map_height ρ K he g
  obtain ⟨C, l, hu, hl⟩ := log_coordinates (A.comp (torus G x).subtype) b d hd
  refine ⟨C, l, ?_, ?_⟩
  · intro t s i k
    rw [← hA, map_mul, map_mul, map_inv]
    exact hu t s i (A k)
  · intro t s h
    rw [← hA]
    exact hl t s h

end Langlands.Endoscopy.LieKernel.TorusGrowth
