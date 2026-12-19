import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieDivision
import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieBound
import Langlands.Endoscopy.Weighted.HyperspecialExponential

/-! # The bracket criterion for a topologically nilpotent tangent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G)

private local instance : LieRing M.LieModule :=
  instAffineKernelLieRing (R := CommRingCat.of ↥𝒪[F]) M.group (A := CommRingCat.of ↥𝒪[F])

private theorem mem_iff_tangent (X : Additive (lieKernel G F)) :
    X ∈ hyperspecialLattice M ↔ ∃ x, modelTangent M x = X := by
  change (GenericLie.equiv ↥𝒪[F] G).symm X ∈ M.lieLattice ↔ _
  rw [IntegralModel.mem_lieLattice]
  exact exists_congr fun _ => LinearEquiv.eq_symm_apply _

variable {X : Additive (lieKernel G F)} {n : ℕ} (ρ : MatrixRepresentation M.group (Fin n))

/-- If a scalar multiple of the generic tangent is integral, its brackets
are divisible by that scalar whenever the original tangent preserves the lattice. -/
private theorem bracket_divisible (hρ : Mono ρ.hom.hom)
    (had : ∀ Y ∈ hyperspecialLattice M, ⁅X, Y⁆ ∈ hyperspecialLattice M)
    {r : ↥𝒪[F]} {x : M.LieModule} (he : modelTangent M x = (r : F) • X) (y : M.LieModule) :
    ∃ z : M.LieModule, ⁅x, y⁆ = r • z := by
  obtain ⟨z, hz⟩ := (mem_iff_tangent M _).mp
    (had (modelTangent M y) ((mem_iff_tangent M _).mpr ⟨y, rfl⟩))
  refine ⟨z, modelTangent_injective M ?_⟩
  rw [modelTangent_bracket M ρ hρ, he, smul_lie, modelTangent_smul, hz]

private theorem bracket_mem (hρ : Mono ρ.hom.hom) (hX : X ∈ hyperspecialLattice M) :
    ∀ Y ∈ hyperspecialLattice M, ⁅X, Y⁆ ∈ hyperspecialLattice M := by
  intro Y hY
  obtain ⟨x, rfl⟩ := (mem_iff_tangent M X).mp hX
  obtain ⟨y, rfl⟩ := (mem_iff_tangent M Y).mp hY
  exact (mem_iff_tangent M _).mpr ⟨⁅x, y⁆, modelTangent_bracket M ρ hρ x y⟩

private theorem integral_of_reduction (hM : IsReductive M.group) (hρ : Mono ρ.hom.hom)
    (h₂ : (2 : AlgebraicClosure (ResidueField ↥𝒪[F])) ≠ 0)
    (had : ∀ Y ∈ hyperspecialLattice M, ⁅X, Y⁆ ∈ hyperspecialLattice M)
    (hn : ∀ (r : ↥𝒪[F]) (x : M.LieModule), ¬ IsUnit r → modelTangent M x = (r : F) • X →
      IsNilpotent ((algebraMap ↥𝒪[F] (AlgebraicClosure (ResidueField ↥𝒪[F]))).mapMatrix
        (ρ.kernelDifferential (CommRingCat.of ↥𝒪[F]) x))) : X ∈ hyperspecialLattice M := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible ↥𝒪[F]
  obtain ⟨m, hm⟩ := exists_pow_mem (M := M) hM.smooth hπ ((GenericLie.equiv ↥𝒪[F] G).symm X)
  have hx : ∃ x, modelTangent M x = ((π ^ m : ↥𝒪[F]) : F) • X := by
    obtain ⟨x, hx⟩ := (M.mem_lieLattice _).mp hm
    refine ⟨x, ?_⟩
    unfold modelTangent
    rw [hx, GenericLie.smul_def, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  clear hm
  induction m with
  | zero =>
    rw [pow_zero, Subring.coe_one, one_smul] at hx
    exact (mem_iff_tangent M X).mpr hx
  | succ m ih =>
    obtain ⟨x, hx⟩ := hx
    have hr : ¬ IsUnit (π ^ (m + 1)) := by
      rw [pow_succ]
      exact fun h => hπ.not_isUnit (isUnit_of_mul_isUnit_right h)
    let k := AlgebraicClosure (ResidueField ↥𝒪[F])
    have hc (y : M.LieModule) : lieKernelMapLinear M.group (Algebra.ofId ↥𝒪[F] k) ⁅x, y⁆ = 0 := by
      obtain ⟨z, hz⟩ := bracket_divisible M ρ hρ had hx y
      rw [hz, map_smulₛₗ]
      change algebraMap ↥𝒪[F] k (π ^ (m + 1)) • _ = _
      rw [nonunit_vanishes _ hr, zero_smul]
    have hz := fibre_zero ρ k h₂ hM hρ x hc (hn _ x hr hx)
    obtain ⟨y, hy⟩ := divisible_of_matrix_zero (M := M) hM.smooth hπ ρ hρ x hz
    apply ih
    refine ⟨y, ?_⟩
    have hnz : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
    apply smul_right_injective (Additive (lieKernel G F)) hnz
    dsimp only
    rw [← modelTangent_smul, hy, hx, pow_succ', Subring.coe_mul, mul_smul]

/-- On topologically nilpotent elements, the bracket action detects membership
in the Lie lattice of a reductive integral model under the group bound. -/
theorem mem_hyperspecialLattice_iff [CharZero F] (hM : IsReductive M.group)
    (hb : WaldspurgerGroupBound F G) {X : Additive (lieKernel G F)} (ht : IsTopNilpotent G X) :
    X ∈ hyperspecialLattice M ↔ ∀ Y ∈ hyperspecialLattice M, ⁅X, Y⁆ ∈ hyperspecialLattice M := by
  obtain ⟨n, ρ, hρ⟩ := exists_faithful M hM
  refine ⟨bracket_mem M ρ hρ, fun had => ?_⟩
  by_cases hX : X = 0
  · rw [hX, mem_iff_tangent]
    exact ⟨0, by rw [modelTangent, map_zero, map_zero]⟩
  have hG : IsConnectedReductive G :=
    (hM.isConnectedReductive_algebraMap F).of_iso M.genericIso.symm
  apply integral_of_reduction M ρ hM hρ (two_ne_zero hG hb hX) had
  intro r x hr he
  refine nilpotent_of_tendsto _ _ r hr ?_ (ht n (M.genericRep ρ))
  rw [← modelTangent_matrix M ρ, he, map_smul]

end Langlands.Endoscopy.Weighted.IntegralExponential
