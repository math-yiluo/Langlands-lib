import Langlands.Endoscopy.Weighted.IntegralPositionCocycle
import Langlands.Endoscopy.Weighted.TorusPositionCount
import Langlands.Endoscopy.Weighted.PinnedUnramifiedDescent
import Langlands.Endoscopy.Weighted.GeometricIntegralPoint
import Langlands.Endoscopy.Weighted.ScalarInvariant

/-! # The integral support inside centralizer cohomology -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000


variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
open GroupScheme.TorusPointsTensorGalois LocalDuality TwistedConjugacy Representation

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "T₀" => GaloisPointComparison.baseChanged F (L) T.toGrp

/-- A torus cohomology class represented by an unramified cocycle in `J`. -/
def IntegralPositionClass (J : Subgroup (rationalPoints T₀)) (q : TorusH1 F Ω T) : Prop :=
  ∃ z : Gal((L)/F) → rationalPoints T₀, IsPositionCocycle z ∧ (∀ σ, z σ ∈ J) ∧
    ∃ u : Cocycle Gal(Ω/F) (Points Ω T.toGrp), q.val = Quotient.mk _ u ∧
      ∀ σ : Gal(Ω/F), u.val σ = towerPoint Ω T.toGrp (z (σ.restrictNormal (L)))

namespace GeometricLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {y : Space G}
    (j : T.toGrp ⟶ G) (hj : (Lie.elementCentralizer G y.toMul).IsRepresentedBy j)
local notation "G₀" => GaloisPointComparison.baseChanged F (L) G
private local instance affineL : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

theorem towerPoint_action_iff (x y : Space G) (d : rationalPoints G₀) :
    d • RationalLie.extend (L) y = RationalLie.extend (L) x ↔
      towerPoint Ω G d • (extend Ω G y).val = (extend Ω G x).val := by
  have h := towerPoint_smul (E := L) (K := Ω) (G := G) 1 x
  rw [one_smul, map_one, one_smul] at h
  rw [← towerPoint_smul, ← h, (Lie.kernelBaseChangeLinearEquiv F (L) G Ω).injective.eq_iff]
  exact ⟨fun e => by rw [e], fun e => Lie.lieKernelMapLinear_base_injective (L) Ω G₀ e⟩

variable {z : Gal((inertiaFixedField F)/F) →
    rationalPoints (GaloisPointComparison.baseChanged F (inertiaFixedField F) T.toGrp)}
    {d : rationalPoints (GaloisPointComparison.baseChanged F (inertiaFixedField F) G)}
    (hz : ∀ σ, rationalPoints.map ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map j)
      (z σ) = positionDefect d σ)
local notation "p" => towerPoint Ω G d⁻¹

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hz in
theorem towerPoint_boundary (σ : Gal(Ω/F)) :
    towerPoint Ω T.toGrp (z (σ.restrictNormal (L))) ≫ j.hom.hom = (p)⁻¹ * (σ • (p)) := by
  rw [← towerPoint_map, hz, positionDefect, map_mul, map_inv, towerPoint_restrictNormal,
    map_inv, inv_inv, smul_inv']

omit [LocallyOfFiniteType G.X.hom] in
include hz hj in
theorem towerPoint_transporter :
    ∃ g : Transporter (Points Ω G) (extend Ω G y), g.val = p := by
  refine ⟨⟨p, fun σ => ?_⟩, rfl⟩
  have he := (centralizerPoints Ω G y j hj (towerPoint Ω T.toGrp (z (σ.restrictNormal (L))))).property
  change (towerPoint Ω T.toGrp (z (σ.restrictNormal (L))) ≫ j.hom.hom) •
    (extend Ω G y).val = (extend Ω G y).val at he
  rw [towerPoint_boundary j hz, mul_smul] at he
  rw [smul_distrib_smul, (extend Ω G y).property σ]
  exact (inv_smul_eq_iff.mp he)

omit [LocallyOfFiniteType G.X.hom] in
include hz in
theorem centralizerCocycle_towerPoint (g : Transporter (Points Ω G) (extend Ω G y))
    (hg : g.val = p) (σ : Gal(Ω/F)) :
    (centralizerCocycle Ω G y j hj g).val σ = towerPoint Ω T.toGrp (z (σ.restrictNormal (L))) := by
  let _ := hj.1
  apply (cancel_mono j.hom.hom).mp
  rw [centralizerCocycle_comp, hg, towerPoint_boundary j hz]

end GeometricLie

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : U.Normalized) (b : RegularParameter π ρ S) (A : C.ToralModel)
    (j : T.toGrp ⟶ C.M) (hj : (Lie.elementCentralizer C.M (U.y b).toMul).IsRepresentedBy j)
    (ho : UnramifiedIntegralOrbit A.levi (U.y b))

include ho in
theorem integralPositionClass_of_mem [IsAffine T.X.left] {c : LeviClasses (U.y b)}
    (hc : c ∈ U.baseSupport h b) :
    IntegralPositionClass (torusUnits j A.levi) (classInvariant Ω C.M (U.y b) j hj (U.orbit b).A c) := by
  obtain ⟨d, hd⟩ := (U.mem_baseSupport_iff_transport h b c A ho).mp hc
  obtain ⟨z, hz, hu, he⟩ := hd.lift_defect j hj
  obtain ⟨g, hg⟩ := towerPoint_transporter j hj he
  have ha : endpoint Ω C.M (U.y b) g = U.baseEndpoint b c := by
    apply Lie.lieKernelMapLinear_base_injective F Ω C.M
    change (GeometricLie.extend Ω C.M (endpoint Ω C.M (U.y b) g)).val =
      (GeometricLie.extend Ω C.M (U.baseEndpoint b c)).val
    rw [extend_endpoint, hg, ← towerPoint_action_iff, ← hd.action, inv_smul_smul]
  have hclass : rationalClass _ _ g = c := by
    refine Eq.trans ?_ ((U.orbit b).A.class_repr c)
    exact (rationalClass_eq_iff Ω C.M (U.y b) g ((U.orbit b).A.repr c)).mpr
      ⟨1, by rw [one_smul]; exact ha.symm⟩
  exact ⟨z, hz, hu, _, classInvariant_repr j hj _ c g hclass,
    centralizerCocycle_towerPoint j hj he g hg⟩

include ho in
theorem exists_mem_of_integralPositionClass {q : TorusH1 F Ω T}
    (hq : IntegralPositionClass (torusUnits j A.levi) q) :
    ∃ c ∈ U.baseSupport h b, classInvariant Ω C.M (U.y b) j hj (U.orbit b).A c = q := by
  obtain ⟨z, hz, hu, u, hq, he⟩ := hq
  obtain ⟨d, hd, hdef⟩ := (hz.map j).integral_boundary A.levi A.reductive hu
  have hf (σ) := (hdef σ).symm
  obtain ⟨g, hg⟩ := towerPoint_transporter j hj hf
  let c := rationalClass _ _ g
  refine ⟨c, ?_, ?_⟩
  · have ha : d⁻¹ • RationalLie.extend (L) (U.y b) =
        RationalLie.extend (L) (endpoint Ω C.M (U.y b) g) := by
      rw [towerPoint_action_iff, ← hg, extend_endpoint]
    have hm : endpoint Ω C.M (U.y b) g ∈ lattice A.levi := by
      rw [← extend_mem_unramifiedLattice_iff, ← ha]
      exact smul_mem_unramifiedLattice A.levi (inv_mem hd)
        ((extend_mem_unramifiedLattice_iff _ _).mpr ho.integral)
    obtain ⟨m, hm'⟩ := (rationalClass_eq_iff Ω C.M (U.y b) ((U.orbit b).A.repr c) g).mp
      ((U.orbit b).A.class_repr c)
    exact (U.mem_baseSupport_iff h b c A.levi A.inclusion A.closed).mpr
      ⟨m, by rw [← hm', inv_smul_smul]; exact hm⟩
  · have hc : centralizerCocycle Ω C.M (U.y b) j hj g = u :=
      Subtype.ext (funext fun σ => (centralizerCocycle_towerPoint j hj hf g hg σ).trans (he σ).symm)
    apply Subtype.ext
    rw [classInvariant_repr j hj _ c g rfl, hc, hq]

include ho in
theorem image_baseSupport [IsAffine T.X.left] :
    classInvariant Ω C.M (U.y b) j hj (U.orbit b).A '' U.baseSupport h b = {q | IntegralPositionClass (torusUnits j A.levi) q} := by
  ext q
  exact ⟨fun ⟨_, hc, he⟩ => he ▸ U.integralPositionClass_of_mem h b A j hj ho hc,
    U.exists_mem_of_integralPositionClass h b A j hj ho⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
