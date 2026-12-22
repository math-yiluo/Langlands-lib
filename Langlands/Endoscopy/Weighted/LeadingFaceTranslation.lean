import Langlands.Endoscopy.Weighted.LeadingFaceWeight
import Langlands.Endoscopy.Weighted.LeadingHeightMotion
import Langlands.Endoscopy.Weighted.FacetModelPieces

/-! # Translated face characters for paired height motions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.LeadingFan

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {Z : ToralPoint D (AlgebraicClosure k)} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ v : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {f : LeadingFan t S u e} {J : Residual t v}

/-- A relative translation of the Levi height, in the common ambient coordinates. -/
def shift (f : LeadingFan t S u e) (c : t.flat e S) : f.b :=
  ⟨⟨c.val, t.flat_anti e (Set.empty_subset _) c.property⟩, by rw [f.flat]; exact c.property⟩

theorem Charts.coord_eq_shift (A₁ : f.Charts H) (c : t.flat e S) :
    A₁.C.coord (Y.M.eval t e c) = f.shift c :=
  Subtype.ext (Subtype.ext (A₁.coord c))

namespace Pair

variable {C : CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i f.r f.R₀ f.b f.a}
  {Q : Finset (t.flat e ∅)} (Dq : f.Pair H C Q) (U : Y.At J)

/-- Translation by a Levi element is addition in the argument of the splitting
function. The mass distribution can therefore be taken at the untranslated point. -/
theorem character_map_mul (m : rationalPoints Y.M.G) (y : rationalPoints Y.C.G)
    (h' : u.flat e (f.Tg Q ∩ T)) :
    Dq.character U (rationalPoints.map Y.i m * y) h' =
      Dq.G.faceCharacter U y f.r f.b Q (fun h => f.κ Q h' h + C.coord (valuationHeight Y.M.G m)) := by
  have h := Dq.offsetCharacter_eq U m⁻¹ y h'
  rw [inv_inv] at h
  rw [← h]
  unfold CentralizerChambers.FacePair.offsetCharacter
  rw [inv_inv, Dq.facePair.heightCharacter_map_mul C]
  erw [Dq.G.heightCharacter_eq_massCharacter U Dq.pair Dq.ambient]
  unfold Inherited.Parabolic.faceCharacter Inherited.Parabolic.massCharacter
  refine finsum_congr fun z => ?_
  obtain ⟨hm, hres, hc⟩ := Dq.hκ h' z
  have hh := faceSplitting_comp f.r f.b Q Dq.G.j C.coord Dq.coord (hm + valuationHeight Y.M.G m)
  rw [AddMonoidHom.add_comp, hres, map_add, hc] at hh
  exact congrArg (fun x : ℂ => Dq.G.mass U y z • x) hh

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {o' : Y'.LeadingInput d Z}
  {H' : Inherited.Centralized o' u w₀}
  {C' : CentralizerChambers Y'.base.model H'.H.base.model H'.j Y'.i H'.H.i f.r f.R₀ f.b f.a}

/-- Factoring a height motion leaves the same translation on both sides of
the comparison. The reference Levi elements can be chosen separately. -/
theorem character_eq_of_heightMotion (hL : HeightLawStatement.{i,x,y,r,u,u',w}) {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (hv₀ : t.Position v₀) (hv : t.Position v) (hd : Finite (t.grade v d))
    (Dq' : f.Pair H' C' Q) (U' : Y'.At J) {v' : ToralPoint D ℚ} {b₀ : t.flat e R}
    {c : t.flat e S} {l₀ : rationalPoints Y.M.G} {l₀' : rationalPoints Y'.M.G}
    {z : rationalPoints Y.C.G} {z' : rationalPoints Y'.C.G} (hv' : t.Position v')
    (hm : HeightMotion (C := Y.C) (M := Y.M) Y.i l₀ z v v' c b₀)
    (hm' : HeightMotion (C := Y'.C) (M := Y'.M) Y'.i l₀' z' v v' c b₀)
    (hc : C.coord (Y.M.eval t e c) = f.shift c)
    (hc' : C'.coord (Y'.M.eval t e c) = f.shift c) :
    Dq.character U (rationalPoints.map Y.i l₀⁻¹ * z) =
      Dq'.character U' (rationalPoints.map Y'.i l₀'⁻¹ * z') := by
  obtain ⟨l, y, rfl, hy, hl, hb⟩ := hm
  obtain ⟨l', y', rfl, hy', hl', hb'⟩ := hm'
  have h₁ : valuationHeight Y.M.G (l₀⁻¹ * l) = Y.M.eval t e c := by
    rw [valuationHeight_mul, valuationHeight_inv, add_comm, ← sub_eq_add_neg, hl]
  have h₂ : valuationHeight Y'.M.G (l₀'⁻¹ * l') = Y'.M.eval t e c := by
    rw [valuationHeight_mul, valuationHeight_inv, add_comm, ← sub_eq_add_neg, hl']
  funext h'
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, Dq.character_map_mul,
    Dq'.character_map_mul, h₁, h₂, hc, hc']
  exact Dq.G.faceCharacter_eq_of_heightLaw U hL (d := d) hN hX he hv₀ hv hd Dq'.G U' v' b₀
    y y' hv' hy.bounds hy'.bounds hb hb' f.r f.b Q _

end Pair
end Langlands.Endoscopy.Weighted.Facet.LeadingFan
