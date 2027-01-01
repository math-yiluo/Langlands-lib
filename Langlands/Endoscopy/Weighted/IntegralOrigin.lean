import Langlands.Endoscopy.Weighted.IntegralBaseComparison
import Langlands.Endoscopy.Weighted.OrdinaryInvariant

/-! # Integral torus cocycles at a rational translate -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open GroupScheme.TorusPointsTensorGalois LocalDuality TwistedConjugacy Representation
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "L" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "T₀" => GaloisPointComparison.baseChanged F (L) T.toGrp

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A rational translate in the lattice with transitive integral geometric
class over the maximal unramified extension. -/
structure IntegralOrigin (M : IntegralModel ↥𝒪[F] F G) (y : Space G) where
  a : rationalPoints G
  orbit : UnramifiedIntegralOrbit M (a • y)

namespace IntegralOrigin
variable {M : IntegralModel ↥𝒪[F] F G} {y : Space G} (O : IntegralOrigin M y)
    (j : T.toGrp ⟶ G) (hj : (Lie.elementCentralizer G y.toMul).IsRepresentedBy j)

/-- The embedding of the original torus at the integral translate. -/
abbrev embedding : T.toGrp ⟶ G := j ≫ (G.innerIso O.a).hom

open private conjugated_rep from Langlands.Endoscopy.Weighted.UnramifiedOrbitModel
include hj in
theorem represents : (Lie.elementCentralizer G (O.a • y).toMul).IsRepresentedBy (O.embedding j) :=
  conjugated_rep j y hj O.a

theorem geometric {x : Space G} (hx : GeometricConjugate y x) : GeometricConjugate (O.a • y) x := by
  obtain ⟨g, hg⟩ := hx
  refine ⟨g * (rationalImage Ω O.a)⁻¹, ?_⟩
  rw [GeometricLie.extend_smul, mul_smul, rationalImage, inv_smul_smul, hg]

local notation "G₀" => baseChanged F (L) G
private local instance affineL : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Move the unramified transporter back to the original source without
changing its torus cocycle. -/
theorem transporter {z : Gal((L)/F) → rationalPoints T₀} {d : rationalPoints G₀}
    (hz : ∀ σ, rationalPoints.map ((GroupScheme.baseChange (baseMap F (L))).map (O.embedding j))
      (z σ) = positionDefect d σ) :
    ∃ g : Transporter (Points Ω G) (GeometricLie.extend Ω G y),
      d⁻¹ • RationalLie.extend (L) (O.a • y) = RationalLie.extend (L) (endpoint Ω G y g) ∧
      ∀ σ : Gal(Ω/F), (centralizerCocycle Ω G y j hj g).val σ =
        towerPoint Ω T.toGrp (z (σ.restrictNormal (L))) := by
  obtain ⟨f, hf⟩ := towerPoint_transporter (O.embedding j) (O.represents j hj) hz
  have ha : (f.val * rationalImage Ω O.a) • (GeometricLie.extend Ω G y).val =
      (GeometricLie.extend Ω G (endpoint Ω G (O.a • y) f)).val := by
    rw [extend_endpoint, mul_smul, rationalImage, ← GeometricLie.extend_smul]
  let g : Transporter (Points Ω G) (GeometricLie.extend Ω G y) :=
    ⟨_, ha.symm ▸ (GeometricLie.extend Ω G (endpoint Ω G (O.a • y) f)).property⟩
  refine ⟨g, ?_, ?_⟩
  · rw [towerPoint_action_iff, ← hf, extend_endpoint, show g.val = _ * rationalImage Ω O.a from rfl,
      mul_smul, rationalImage, ← GeometricLie.extend_smul]
  · rw [← centralizerCocycle_shift (O.represents j hj) hj (n := O.a) rfl f g rfl]
    exact centralizerCocycle_towerPoint (O.embedding j) (O.represents j hj) hz f hf

end IntegralOrigin
end RationalLie

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : U.Normalized) (b : RegularParameter π ρ S) (A : C.ToralModel)
    (O : IntegralOrigin A.levi (U.y b))
    (j : T.toGrp ⟶ C.M) (hj : (Lie.elementCentralizer C.M (U.y b).toMul).IsRepresentedBy j)

theorem origin_transport {c : LeviClasses (U.y b)} (hc : c ∈ U.baseSupport h b) :
    ∃ d, IntegralTransport A.levi (O.a • U.y b) (U.baseEndpoint b c) d := by
  obtain ⟨g, hg⟩ := (U.mem_baseSupport_iff h b c A.levi A.inclusion A.closed).mp hc
  exact O.orbit.transport (O.geometric (U.baseEndpoint_geometric b c)) hg

/-- The integral support in the original cohomology coordinates uses the
unit subgroup computed at the translated embedding. -/
theorem image_baseSupport_at [IsAffine T.X.left] :
    classInvariant Ω C.M (U.y b) j hj (U.orbit b).A '' U.baseSupport h b =
      {q | IntegralPositionClass (torusUnits (O.embedding j) A.levi) q} := by
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, hd⟩ := U.origin_transport h b A O hc
    obtain ⟨z, hz, hu, he⟩ := hd.lift_defect (O.embedding j) (O.represents j hj)
    obtain ⟨g, hg, hg'⟩ := O.transporter j hj he
    have ha : endpoint Ω C.M (U.y b) g = U.baseEndpoint b c := by
      have hd' := (towerPoint_action_iff _ _ d).mp hd.action
      rw [towerPoint_action_iff, ← hd', map_inv, inv_smul_smul] at hg
      exact Lie.lieKernelMapLinear_base_injective F Ω C.M hg.symm
    have hclass : rationalClass _ _ g = c := by
      refine Eq.trans ?_ ((U.orbit b).A.class_repr c)
      exact (rationalClass_eq_iff Ω C.M (U.y b) g ((U.orbit b).A.repr c)).mpr
        ⟨1, by rw [one_smul]; exact ha.symm⟩
    exact ⟨z, hz, hu, _, classInvariant_repr j hj _ c g hclass, hg'⟩
  · rintro ⟨z, hz, hu, u, hq, he⟩
    obtain ⟨d, hd, hdef⟩ := (hz.map (O.embedding j)).integral_boundary A.levi A.reductive hu
    obtain ⟨g, ha, hg⟩ := O.transporter j hj (d := d) (z := z) (fun σ => (hdef σ).symm)
    let c := rationalClass _ _ g
    refine ⟨c, ?_, ?_⟩
    · have hm : endpoint Ω C.M (U.y b) g ∈ lattice A.levi := by
        rw [← extend_mem_unramifiedLattice_iff, ← ha]
        exact smul_mem_unramifiedLattice A.levi (inv_mem hd)
          ((extend_mem_unramifiedLattice_iff _ _).mpr O.orbit.integral)
      obtain ⟨m, hm'⟩ := (rationalClass_eq_iff Ω C.M (U.y b) ((U.orbit b).A.repr c) g).mp
        ((U.orbit b).A.class_repr c)
      exact (U.mem_baseSupport_iff h b c A.levi A.inclusion A.closed).mpr
        ⟨m, by rw [← hm', inv_smul_smul]; exact hm⟩
    · have hc : centralizerCocycle Ω C.M (U.y b) j hj g = u :=
        Subtype.ext (funext fun σ => (hg σ).trans (he σ).symm)
      apply Subtype.ext
      rw [classInvariant_repr j hj _ c g rfl, hc, hq]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
