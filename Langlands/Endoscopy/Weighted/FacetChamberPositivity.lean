import Langlands.Endoscopy.Weighted.FacetChamberEquiv
import Langlands.Endoscopy.Weighted.FacetRadicalSign

/-! # Positivity of the negative chamber heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open scoped CategoryTheory.MonObj ValuativeRel RealInnerProductSpace

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {I : Set D.I} {W : Words I}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {N : ℕ}

namespace Inherited

/-- **The radical forms decrease across the walls.** For chamber parabolics `a` and `b` whose
chambers are adjacent along `v`, the form of a radical determinant of `b` is smaller at `v` than
the form of a radical determinant of `a`. -/
def FormLtAcrossWalls (Y : Inherited t S W v₀ e P) : Prop :=
  ∀ {a b : Fin (Y.parabolics.n + 1)} {v : t.inside e S},
    IsAdjacentAlong (t.rootVectors e R) (t.inside e S) (Y.chamberMap a).val
      (Y.chamberMap b).val v →
    ∀ (Z : Y.RadicalModel a) (Z' : Y.RadicalModel b), Z'.form v < Z.form v

variable (Y : Inherited t S W v₀ e P)

/-- **Positivity of the negative chamber heights**, from the rational parabolics of the faces
and the comparison across each wall of the forms of the radical determinants. -/
theorem isPositiveOrthogonalSet_of_form_lt (h3 : FaceParabolicStatement.{i,x,y,r,u,v})
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (hv₀ : t.Position v₀) (hlt : Y.FormLtAcrossWalls)
    (g : rationalPoints Y.C.G) :
    IsPositiveOrthogonalSet (t.rootVectors e R) (t.inside e S)
      (-Y.chamberHeights Y.chamberEquiv g) := by
  intro p hp p' hp' v hv
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (Y.neg_chamberHeights_sub_mem_span h3 hN hX he hv₀ hp hp' hv g)
  set b := Y.chamberEquiv.symm ⟨p, hp⟩ with hb_def
  set b' := Y.chamberEquiv.symm ⟨p', hp'⟩ with hb'_def
  have hb : (Y.chamberMap b).val = p := by
    rw [← Y.chamberEquiv_apply, hb_def, Equiv.apply_symm_apply]
  have hb' : (Y.chamberMap b').val = p' := by
    rw [← Y.chamberEquiv_apply, hb'_def, Equiv.apply_symm_apply]
  have hP : (-Y.chamberHeights Y.chamberEquiv g) p =
      -Y.coord ((Y.parabolics.chart b).height g) := by
    simp only [Pi.neg_apply, chamberHeights, dite_eq_left hp, b]
  have hP' : (-Y.chamberHeights Y.chamberEquiv g) p' =
      -Y.coord ((Y.parabolics.chart b').height g) := by
    simp only [Pi.neg_apply, chamberHeights, dite_eq_left hp', b']
  obtain ⟨Z⟩ := Y.nonempty_radicalModel b
  obtain ⟨Z'⟩ := Y.nonempty_radicalModel b'
  have h1 := Z.form_height_sub_nonpos b' g
  have h2 := Z'.form_height_sub_nonpos b g
  have hd : Y.coord ((Y.parabolics.chart b).height g) -
      Y.coord ((Y.parabolics.chart b').height g) = -(s • v) := by
    rw [hs, hP, hP']
    abel
  have hd' : Y.coord ((Y.parabolics.chart b').height g) -
      Y.coord ((Y.parabolics.chart b).height g) = s • v := by
    rw [← neg_sub, hd, neg_neg]
  rw [hd, map_neg, map_smul, smul_eq_mul, neg_nonpos] at h1
  rw [hd', map_smul, smul_eq_mul] at h2
  have hlt' := hlt (by rw [hb, hb']; exact hv) Z Z'
  refine ⟨s, ?_, hs.symm⟩
  exact nonneg_of_mul_nonneg_left (by rw [mul_sub]; linarith) (sub_pos.mpr hlt')

end Inherited

end Langlands.Endoscopy.Weighted.Facet
