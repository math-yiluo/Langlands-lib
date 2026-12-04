import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import Langlands.Correspondence.Laumon.EndProjectiveStalk
import Langlands.Correspondence.Laumon.KernelAcyclicity
import Langlands.Correspondence.Laumon.TameInfinityBlowUp

/-!
# Open subcharts of the tame infinity chart

The tame chart embeds into the compactified Fourier chart over the target trait by the chart at
infinity on the source projective line. The locus of the source coordinate `t` being a unit
maps to the punctured affine source line with coordinate `x = t⁻¹`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "rS" => endTrait k FourierEnd.dualInfinity
local notation "K₀" => Spec (CommRingCat.of k)
local notation "p" => tameInfinityProjection k
local notation "X" => tameInfinityChart k
local notation "g" => tameInfinityChartToLine k
local notation "p∞" => infiniteFourierProjection k
local notation "b∞" => infiniteFourierTargetTrait k
local notation "V" => pullback p∞ b∞
local notation "q" => fourierTraitProjection p∞ b∞
local notation "t" => AffineSpace.coord rS PUnit.unit
local notation "rι" => endStrictRingHom k
local notation "D₀" => ProjectiveLine K₀
local notation "f∞" => ProjectiveLine.infinityChart K₀
local notation "fₐ" => ProjectiveLine.affineChart K₀

/-- The arithmetic projection of the compactified infinity chart to the source projective line. -/
abbrev tameInfiniteChartToProjectiveSource : V ⟶ D₀ :=
  pullback.fst p∞ b∞ ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom

private theorem targetTrait_over : b∞ ≫ (fourierDualCompletion k).hom = endTraitBase k := by
  change (endTraitToChart k .dualInfinity ≫ infinityChart K₀) ≫ (D₀ ↘ K₀) = _
  rw [Category.assoc, infinityChart_eq, ProjectiveLine.infinityChart_over, endTraitToChart_over]

private theorem infiniteChartToProjectiveSource_isPullback :
    IsPullback (tameInfiniteChartToProjectiveSource k) q (D₀ ↘ K₀) (endTraitBase k) := by
  have sq := (IsPullback.of_hasPullback p∞ b∞).paste_horiz
    (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom)
  rw [targetTrait_over k] at sq
  exact sq

/-- The inclusion of the affine source chart at infinity into the compactified Fourier chart. -/
def tameInfinityToInfiniteChart : X ⟶ V :=
  (infiniteChartToProjectiveSource_isPullback k).lift (g ≫ f∞) p
    (by rw [Category.assoc, ProjectiveLine.infinityChart_over, AffineSpace.map_over]; rfl)

/-- The inclusion is over the target trait. -/
theorem tameInfinityToInfiniteChart_over : tameInfinityToInfiniteChart k ≫ q = p :=
  IsPullback.lift_snd (infiniteChartToProjectiveSource_isPullback k) _ _ _

/-- The inclusion projects to the chart at infinity in the source projective line. -/
theorem tameInfinityToInfiniteChart_source :
    tameInfinityToInfiniteChart k ≫ tameInfiniteChartToProjectiveSource k = g ≫ f∞ :=
  IsPullback.lift_fst (infiniteChartToProjectiveSource_isPullback k) _ _ _

/-- The affine source chart at infinity is an open subscheme of the compactified chart: it is
the base change of the chart at infinity of the source projective line. -/
instance isOpenImmersion_tameInfinityToInfiniteChart :
    IsOpenImmersion (tameInfinityToInfiniteChart k) := by
  have outer : IsPullback (tameInfinityToInfiniteChart k ≫ q) g (endTraitBase k)
      (f∞ ≫ (D₀ ↘ K₀)) := by
    rw [tameInfinityToInfiniteChart_over, ProjectiveLine.infinityChart_over]
    exact (AffineSpace.isPullback_map (endTraitBase k)).flip
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_right outer (tameInfinityToInfiniteChart_source k)
      (infiniteChartToProjectiveSource_isPullback k).flip).flip inferInstance

/-- The open `t ≠ 0` of the arithmetic tame chart. -/
def tameInfinityPuncturedOpen : (X).Opens := (X).basicOpen t

local notation "U" => tameInfinityPuncturedOpen k
local notation "v" => Scheme.Opens.ι U
local notation "pU" => v ≫ p
local notation "v∞" => v ≫ tameInfinityToInfiniteChart k

/-- The punctured tame chart lies over the target trait in the compactified chart. -/
theorem tameInfinityPuncturedToInfiniteChart_over : v∞ ≫ q = pU := by
  rw [Category.assoc, tameInfinityToInfiniteChart_over]

/-- The coordinate unit on the punctured source chart. -/
abbrev tameInfinitySourceUnit : Γ((U).toScheme, ⊤)ˣ := (X).basicOpenUnit t

/-- The punctured chart's map to the source punctured line with coordinate `x = 1/t`. -/
def tameInfinityPuncturedToGm : (U).toScheme ⟶ gmOpen k :=
  gmUnitHom k (pU ≫ endTraitBase k) (↑((tameInfinitySourceUnit k)⁻¹)) (Units.isUnit _)

/-- Inversion on the punctured line, defined by inverting its coordinate unit. -/
def gmCoordinateInversion : (gmOpen k).toScheme ⟶ (gmOpen k).toScheme :=
  gmUnitHom k (gmStructure k) ↑((gmCoordinate_isUnit k).unit⁻¹) (Units.isUnit _)

/-- Inversion on the punctured line preserves its map to the base field. -/
theorem gmCoordinateInversion_over : gmCoordinateInversion k ≫ gmStructure k = gmStructure k :=
  gmUnitHom_comp_gmStructure _ _ _

/-- Inverting the coordinate `x = 1/t` recovers the tame source coordinate. -/
theorem tameInfinityPuncturedToGm_comp_inversion :
    tameInfinityPuncturedToGm k ≫ gmCoordinateInversion k =
      gmUnitHom k (pU ≫ endTraitBase k) (↑(tameInfinitySourceUnit k)) (Units.isUnit _) := by
  apply gm_hom_ext
  · rw [Category.assoc, gmCoordinateInversion_over]
    simp [tameInfinityPuncturedToGm]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmCoordinateInversion,
      gmUnitHom_appTop_gmCoordinate, gmUnitHom_appTop_gmCoordinate]
    have he : (Units.map (tameInfinityPuncturedToGm k).appTop.hom) (gmCoordinate_isUnit k).unit =
        (tameInfinitySourceUnit k)⁻¹ := Units.ext (by
      simp [tameInfinityPuncturedToGm])
    have h2 := congrArg (fun w : Γ((U).toScheme, ⊤)ˣ ↦ ((w⁻¹ : Γ((U).toScheme, ⊤)ˣ) :
      Γ((U).toScheme, ⊤))) he
    simp only [inv_inv, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass] at h2
    exact h2

/-- The inverse-coordinate map on the chart overlap has the expected projection to the
projective source. -/
theorem tameInfinityPuncturedToInfiniteChart_source :
    v∞ ≫ tameInfiniteChartToProjectiveSource k =
      tameInfinityPuncturedToGm k ≫ (gmOpen k).ι ≫ fₐ := by
  rw [Category.assoc, tameInfinityToInfiniteChart_source, ← Category.assoc,
    ← Category.assoc (tameInfinityPuncturedToGm k), tameInfinityPuncturedToGm, gmUnitHom_ι]
  have ht : v ≫ g = AffineSpace.homOfVector (pU ≫ endTraitBase k)
      (fun _ ↦ ↑(tameInfinitySourceUnit k)) := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.map_over, AffineSpace.homOfVector_over, Category.assoc]
      rfl
    · intro j
      cases j
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
        AffineSpace.homOfVector_appTop_coord, tameInfinitySourceUnit, Scheme.basicOpenUnit]
      exact (IsUnit.unit_spec _).symm
  rw [ht]
  simpa only [inv_inv] using
    (ProjectiveLine.homOfVector_comp_affineChart_eq (pU ≫ endTraitBase k)
      ((tameInfinitySourceUnit k)⁻¹)).symm

end Langlands.Henniart.Laumon
