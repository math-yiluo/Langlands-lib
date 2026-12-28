import Langlands.Endoscopy.Weighted.FacetFixerStepIndex
import Langlands.Endoscopy.Weighted.FacetLeviMassIndex
import Langlands.Endoscopy.Weighted.FacetFixerVolume
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof

/-! # Full fixer volumes and Levi masses by subdivision -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup K G

/-- Common reductions at the subdivision points suffice for comparing the
volumes. Both indices at each step are computed in finite groups. -/
theorem fixerVolume_of_commonReduction (hR : CommonReductionStatement.{i,x,y,r,u,u'}) :
    FixerVolumeStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' C E b t v₀ v N
    hp hn hb hb' hC hE hv₀ hv M M' hM hM'
  let f := hC.coordinates
  let g := hE.coordinates
  obtain ⟨e, he, -, -, hf, hg⟩ := hC.common_grid hE f g
  have hi {x y : ToralPoint D ℚ} (hx : t.Position x) (hy : t.Position y)
      (h : NoCrossing R e x y) :
      (C.fixer y).relIndex (C.fixer x) = (E.fixer y).relIndex (E.fixer x) := by
    obtain ⟨Z, ⟨U⟩, ⟨V⟩⟩ := hR hp hn hb hb' hC hE hx f g
    rw [U.relIndex_eq_stepStabilizer hp hn hb hC hx hy he hf h,
      V.relIndex_eq_stepStabilizer hp hn hb' hE hx hy he hg h]
  obtain ⟨n, p, h₀, h₁, hpos, hstep⟩ := NoCrossing.subdivide he hv₀ hv
  have ht := fun l => fullFixerTopology hp hn hb hC (hpos l)
  have ht' := fun l => fullFixerTopology hp hn hb' hE (hpos l)
  have hmass (l : ℕ) : (RationalLie.groupHaar M).real (C.fixer (p l)) =
      (RationalLie.groupHaar M').real (E.fixer (p l)) := by
    induction l with
    | zero =>
      have hm : C.fixer v₀ = M.integralPoints := Subgroup.ext fun x => (hM x).symm
      have hm' : E.fixer v₀ = M'.integralPoints := Subgroup.ext fun x => (hM' x).symm
      rw [h₀, hm, hm', Measure.real, Measure.real, RationalLie.groupHaar_self,
        RationalLie.groupHaar_self]
    | succ l ih =>
      rw [real_eq_relIndex_div_mul _ _ _ (ht l).1 (ht l).2 (ht (l+1)).1 (ht (l+1)).2,
        real_eq_relIndex_div_mul _ _ _ (ht' l).1 (ht' l).2 (ht' (l+1)).1 (ht' (l+1)).2,
        hi (hpos l) (hpos (l+1)) (hstep l), hi (hpos (l+1)) (hpos l) (hstep l).symm, ih]
  have heq := hmass n
  rw [h₁] at heq
  exact heq

/-- Compare the Levi masses using the full fixer criterion in the two Levi
charts and common reductions of full fixers. -/
theorem leviMass_of_commonReduction (hR : CommonReductionStatement.{i,x,y,r,u,u'})
    (hF : LeviFixesStatement.{i,x,y,r,u,w}) (hF' : LeviFixesStatement.{i,x,y,r,u',w}) :
    LeviMassStatement.{i,x,y,r,u,u',w} :=
  leviMass_of_fixerVolume (fixerVolume_of_commonReduction hR) hF hF'
    subsystemTransportStatement subsystemTransportStatement

end Langlands.Endoscopy.Weighted.Facet
