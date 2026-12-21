import Langlands.Endoscopy.Weighted.FixedLeviRow
import Langlands.Endoscopy.Weighted.SimplyConnectedWeight
import Langlands.Endoscopy.Weighted.LocalLieFamily

/-! # Computing the local Lie weight in the real fixed space -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GMFamily GMFamily.RootRestriction MeasureTheory Classical
open scoped RealInnerProductSpace

section Projection

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {I : Type*} [Finite I]

private theorem weight_borel (U : Submodule ℝ V) (Y : I → V)
    [m : MeasurableSpace U] [h : BorelSpace U] :
    arthurWeight volume (fun i => U.orthogonalProjectionOnto (Y i)) = pairedProjectedWeight U Y := by
  have hm := h.measurable_eq
  subst m
  rfl

/-- The Borel structure inherited from the ambient Euclidean space gives
the same hull volume as the intrinsic Borel structure. -/
theorem projectedWeight_eq_paired (U : Submodule ℝ V) (Y : I → V) :
    projectedWeight U Y = pairedProjectedWeight U Y := by
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  exact weight_borel U Y

/-- Moving both the projection space and the family along an isometric
embedding preserves the projected volume. -/
theorem projectedWeight_map (φ : V →ₗᵢ[ℝ] W) (U : Submodule ℝ V) (Y : I → V) :
    projectedWeight (U.map φ.toLinearMap) (fun i => φ (Y i)) = projectedWeight U Y := by
  apply projectedWeight_eq_of_linearIsometryEquiv (mapIsometry φ U)
  rw [← Set.range_comp']
  congr 1
  funext i
  change restrictedRoot (mapSub (φ := φ) U) (φ (Y i)) =
    mapEquiv (φ := φ) U (restrictedRoot U (Y i))
  rw [restrictedRoot_mapSub, res_apply_self]

end Projection

namespace InvariantCut

variable {Γ : Type*} [Group Γ] {D : BasedDatum}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (σ : Γ →* D.datum.Aut) (M S : Set D.I)

theorem relativeFlat_eq_map :
    relativeFlat e σ M S =
      (relativeSpace (relativeRoots e σ S) (inside e σ M)).map (ambient e σ).subtype := by
  rw [relativeSpace, centralSpace_relativeRoots, relativeFlat, ← map_inside e σ M,
    ← map_inside e σ S]
  exact mapSub_inf_orthogonal (φ := (ambient e σ).subtypeₗᵢ) _ _

theorem pairedProjectedWeight_eq {I : Type*} [Finite I] (Y : I → ambient e σ) :
    pairedProjectedWeight (relativeFlat e σ M S) (fun i => (Y i).val) =
      projectedWeight (relativeSpace (relativeRoots e σ S) (inside e σ M)) Y := by
  rw [relativeFlat_eq_map, ← projectedWeight_eq_paired]
  exact projectedWeight_map (ambient e σ).subtypeₗᵢ _ Y

/-- The same central vector regarded inside the real fixed space. -/
def insidePoint (v : fixedFlat e σ M) : inside e σ M :=
  ⟨⟨v.val, ⟨by simp [geometricFlat, BasedDatum.roots], v.property.2⟩⟩, v.property⟩

variable {e σ M S} {I : Type*} [Finite I]

/-- Compute a weight of negative heights from an enumeration of the
relative chambers, ignoring the off-chamber values of `H`. -/
theorem hull_eq (j : parabolics (relativeRoots e σ S) (inside e σ M) ≃ I)
    (Y : I → fixedFlat e σ M) (H : Finset (ambient e σ) → inside e σ M)
    (h : ∀ P, H P.val = insidePoint e σ M (Y (j P))) :
    HeightBlock.hull (relativeRoots e σ S) H =
      pairedProjectedWeight (relativeFlat e σ M S) (fun i => -(Y i).val) := by
  rw [HeightBlock.hull, ← pairedProjectedWeight_eq]
  let U := relativeFlat e σ M S
  let f := fun i => U.orthogonalProjectionOnto (-(Y i).val)
  have he : Set.range (fun P : parabolics (relativeRoots e σ S) (inside e σ M) =>
      U.orthogonalProjectionOnto (-H P.val).val.val) = Set.range f := by
    refine Eq.trans ?_ (j.surjective.range_comp f)
    congr 1
    funext P
    rw [h P]
    rfl
  unfold pairedProjectedWeight arthurWeight
  rw [he]

end InvariantCut

namespace LocalLieFamily
open InvariantCut GroupScheme MulAction Plancherel QuotientIntegration StableOrbit LocalDuality
open scoped ValuativeRel GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (j : parabolics (relativeRoots e ρ Set.univ) (inside e ρ S) ≃ Fin (C.parabolics.n + 1))

/-- Unprojected Iwasawa heights indexed by relative chambers and extended
by zero away from them. -/
def chamberHeight (g : rationalPoints C.G) (P : Finset (ambient e ρ)) : inside e ρ S :=
  if h : P ∈ parabolics (relativeRoots e ρ Set.univ) (inside e ρ S) then
    insidePoint e ρ S (LeviHeight.lift C.P C.L ρ e U.height
      ((C.parabolics.chart (j ⟨P, h⟩)).height g))
  else 0

theorem chamberHeight_apply (g : rationalPoints C.G)
    (P : parabolics (relativeRoots e ρ Set.univ) (inside e ρ S)) :
    U.chamberHeight j g P.val = insidePoint e ρ S
      (LeviHeight.lift C.P C.L ρ e U.height ((C.parabolics.chart (j P)).height g)) := by
  rw [chamberHeight, dite_eq_left P.property]

theorem hull_eq_weight (b : RegularParameter π ρ S) (c : LeviClasses (U.y b))
    (g : rationalPoints C.G) :
    HeightBlock.hull (relativeRoots e ρ Set.univ) (U.chamberHeight j g) =
      arthurWeight (U.family.data b).μ ((U.family.data b).Y c (Quotient.mk _ g)) := by
  rw [U.weight]
  simp only [map_neg, Submodule.coe_neg]
  exact hull_eq j (fun i => LeviHeight.lift C.P C.L ρ e U.height
    ((C.parabolics.chart i).height g)) _ (U.chamberHeight_apply j g)

variable (b : RegularParameter π ρ S) (χ : LeviClasses (U.y b) → ℂ)

/-- Read heights at a chosen representative of each stabilizer coset. -/
def block : HeightBlock (inside e ρ S) :=
  HeightBlock.ofLie (U.family.data b) (U.measures b) χ
    (fun _ t => U.chamberHeight j t.out)

theorem block_value :
    (U.block j b χ).value (relativeRoots e ρ Set.univ) =
      (U.family.data b).value (U.measures b) χ := by
  apply HeightBlock.ofLie_value
  intro c t
  exact (U.hull_eq_weight j b c t.out).trans
    (congrArg (fun z => arthurWeight (U.family.data b).μ ((U.family.data b).Y c z))
      (Quotient.out_eq t))

end LocalLieFamily
end Langlands.Endoscopy.Weighted
