import Langlands.Endoscopy.Weighted.FacetMotionRestriction
import Langlands.Endoscopy.Weighted.FacetMotionDetection
import Langlands.Endoscopy.Weighted.FacetMotionFiniteLift
import Langlands.Endoscopy.Weighted.FacetPairedWord
import Langlands.Galois.Local.SeparableHenselian

/-! # Lifting a cocharacter transporter at the chart origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {S : SplitChart R k}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "Ω" => AlgebraicClosure k

namespace Chart.OriginModel

variable (M : C.OriginModel S)

theorem commute_sections {a b : M.model.integralSections}
    {h h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (ha : M.genericSection a = C.point h) (hb : M.genericSection b = C.point h') :
    Commute a b := by
  apply M.genericSection_injective
  rw [map_mul, map_mul, ha, hb, Chart.point_eq, Chart.point_eq, ← map_mul, ← map_mul,
    ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm h h']

theorem section_pow {a : M.model.integralSections} {l : D.X →ₗ[ℤ] ℤ} {s : Kˣ} {n : ℕ}
    (ha : M.genericSection a = C.point (C.directionPoint l s)) (hs : s ^ n = 1) :
    a ^ n = 1 := by
  apply M.genericSection_injective
  rw [map_pow, ha, Chart.point_eq, ← map_pow, ← MonObj.pow_comp, Chart.directionPoint,
    ← MonObj.pow_comp, ← map_pow, hs, map_one, MonObj.one_comp, MonObj.one_comp,
    map_one, map_one]

/-- Lift a residue transporter while imposing all pairs of cocharacters at once. -/
theorem lift_transporter (z : GeometricLie.Points Ω S.G)
    (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop)
    (hz : ∀ l l', L l l' → S.TransportsPair z l l') :
    ∃ x, M.ReducesPoint x z ∧ ∀ l l', L l l' → C.TransportsPair x l l' := by
  classical
  let : HenselianLocalRing O := sepClosed_henselian _
  obtain ⟨T⟩ := OriginMatrices.nonempty C S
  obtain ⟨J, l, l', n, u, hl, hn, hu, htest⟩ := T.exists_motionTests L
  let s := Units.map (sepClosureIntegers F).subtype.toMonoidHom u
  let t := Units.map B.integerResidue.toMonoidHom u
  have hsec (p : D.X →ₗ[ℤ] ℤ) : ∃ a : M.model.integralSections,
      M.genericSection a = C.point (C.directionPoint p s) ∧
      M.reduce a = S.point (S.directionPoint p t) := M.reducesPoint_direction p u
  choose a ha ha' using fun i : J => hsec (l i)
  choose b hb hb' using fun i : J => hsec (l' i)
  have hc (i j : J) : Commute (a i, b i) (a j, b j) :=
    Prod.ext (M.commute_sections (ha i) (ha j)).eq (M.commute_sections (hb i) (hb j)).eq
  have hp (i : J) : (a i, b i) ^ n = 1 :=
    Prod.ext (M.section_pow (ha i) hu) (M.section_pow (hb i) hu)
  have hred (i : J) : M.special.symm z * M.model.reduction (a i) * (M.special.symm z)⁻¹ =
      M.model.reduction (b i) := by
    apply M.special.injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    change z * M.reduce (a i) * z⁻¹ = M.reduce (b i)
    rw [ha', hb']
    exact hz _ _ (hl i) t
  obtain ⟨x, hx, hax⟩ := FiniteTransporter.lift_commuting M.model M.smooth hn a b hc hp
    (M.special.symm z) hred
  refine ⟨M.genericSection x, ⟨x, rfl, ?_⟩, htest _ ?_⟩
  · change M.special (M.model.reduction x) = z
    rw [hx, MulEquiv.apply_symm_apply]
  · intro i
    have he := congrArg M.genericSection (hax i)
    rw [map_mul, map_mul, ha, hb] at he
    exact he

end Chart.OriginModel

theorem originTransporterLift : OriginTransporterLiftStatement.{i,x,y,r,u} := by
  intro D I R k _ _ N _ _ F _ _ _ _ A B P W C S _ _ _ M z L hz
  exact M.lift_transporter z L hz

theorem motionGeometricLift_of_originRestriction (hres : OriginRestrictionStatement.{i,x,y,r,u})
    (hres' : OriginRestrictionStatement.{i,x,y,r,u'}) :
    MotionGeometricLiftStatement.{i,x,y,r,u,u'} :=
  motionGeometricLift_of_restriction hres hres' originTransporterLift

end Langlands.Endoscopy.Weighted.Facet
