import Langlands.Representation.RealReductive.CompactCartanRootReflection
import Langlands.Representation.RealReductive.DiscreteSeriesInductionCayleyDecompositionStatement
import Langlands.Representation.RealReductive.ParabolicLeviCartanReflectionDescent

/-! # Singular coroot data of fine limits of discrete series -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.identityComponent.lieAlgebra} {α : h →ₗ[ℝ] ℂ}

private theorem isRealizedReflection_of_compactCartan_of_isCompactRoot
    (hh : R.identityComponent.IsCompactCartan h) (hα : R.identityComponent.IsCompactRoot h α) :
    R.identityComponent.IsRealizedReflection R h α := by
  let R₀ := R.identityComponent
  have hImag : R₀.IsImaginaryCartanRoot h α := ⟨hα.1, (compactCartanRootNegation R₀ h hh α hα.1).1⟩
  obtain ⟨X, Y, hXY, _⟩ := R₀.exists_isCompactCartanRootPlane hh.1 hImag hα
  let g := R₀.compactCartanRootReflectionRepresentative α X
  refine ⟨(g : G), fun Z => ?_⟩
  have hz := congrArg (fun W : R₀.lieAlgebra => (W : A))
    (R₀.adjoint_compactCartanRootReflectionRepresentative hh.1 hImag hXY Z)
  simpa only [R₀, coe_adjoint_apply, identityComponent_toUnits] using hz

/-- A compact root of a compact Cartan has a reflection representative in the
full group, obtained from the exponential in the identity component. -/
def compactRootReflectionInFullGroup
    (hh : R.identityComponent.IsCompactCartan h) (hα : R.identityComponent.IsCompactRoot h α) :
    G :=
  (R.isRealizedReflection_of_compactCartan_of_isCompactRoot hh hα).choose

theorem compactRootReflectionInFullGroup_spec
    (hh : R.identityComponent.IsCompactCartan h) (hα : R.identityComponent.IsCompactRoot h α)
    (X : h) :
    (R.toUnits (R.compactRootReflectionInFullGroup hh hα) : A) * (X : R.identityComponent.lieAlgebra) *
        (↑(R.toUnits (R.compactRootReflectionInFullGroup hh hα))⁻¹ : A) =
      (R.identityComponent.rootReflection h α X : R.identityComponent.lieAlgebra) :=
  (R.isRealizedReflection_of_compactCartan_of_isCompactRoot hh hα).choose_spec X

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent

/-- On a compact Cartan of the zero Levi, a root reflection is unrealized
exactly when it has a cocharacter lattice obstruction. -/
theorem hasReflectionLatticeObstruction_iff_not_isRealizedReflection
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    (hR : R.IsConnectedRealPoints) (hh : (M₀).IsCompactCartan h) (hα : (M₀).IsRoot h α) :
    (M₀).HasReflectionLatticeObstruction P.zeroLevi h α ↔
      ¬ (M₀).IsRealizedReflection P.zeroLevi h α := by
  refine ⟨(M₀).not_isRealizedReflection_of_hasReflectionLatticeObstruction P.zeroLevi h α,
    fun h => ?_⟩
  have hnc : ¬ (M₀).IsCompactRoot _ α := fun hc =>
    h ⟨P.zeroLevi.compactRootReflectionInFullGroup hh hc,
      P.zeroLevi.compactRootReflectionInFullGroup_spec hh hc⟩
  obtain ⟨T, U, V, hT, hUV, hbracket⟩ := (M₀).exists_normalizedNoncompactCartanRootPlane hh hα hnc
  exact P.hasReflectionLatticeObstruction_of_not_isRealizedReflection
    (T := T) (U := U) (V := V) hR hh hUV hT hbracket h

/-- In the full zero Levi, fineness of a nondegenerate limit is equivalent to
singular coroot lattice obstructions at the data of a nonzero constituent. -/
theorem isFineLimit_iff_nondegenerateLimit_and_singularCorootData
    (hR : R.IsConnectedRealPoints) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    P.zeroLevi.IsFineLimit δ ↔
      P.zeroLevi.IsNondegenerateLimit δ ∧ P.zeroLevi.HasLimitWithSingularCorootData δ := by
  constructor
  · rintro ⟨hnd, V, hV, hinv, h, lam, Δ, hV₀, hlim, hparam, hsing⟩
    refine ⟨hnd, V, hV, hinv, h, lam, Δ, hV₀, hlim, hparam, fun α hα he => ?_⟩
    exact (P.hasReflectionLatticeObstruction_iff_not_isRealizedReflection hR hlim.1 hα).mpr
      (hsing α hα he)
  · rintro ⟨hnd, V, hV, hinv, h, lam, Δ, hV₀, hlim, hparam, hsing⟩
    refine ⟨hnd, V, hV, hinv, h, lam, Δ, hV₀, hlim, hparam, fun α hα he => ?_⟩
    exact (M₀).not_isRealizedReflection_of_hasReflectionLatticeObstruction P.zeroLevi h α
      (hsing α hα he)

end ParabolicPair

end Langlands.RealReductive
