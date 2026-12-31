import Langlands.Endoscopy.Weighted.AbelianToral
import Langlands.Endoscopy.Weighted.PinnedHitPosition
import Langlands.Endoscopy.Weighted.CentralizerInclusion
import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit

/-! # Regularity in the ambient centralizers of a compact family -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme MulAction RationalLie GeometricLie ActionOrbital CentralProjection
open scoped GroupScheme.Lie.FieldLie RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] actualDescentPointTop
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem commute_map {G H : Type*} [Group G] [Group H] (f : G →* H) {C : Subgroup G}
    (hc : IsMulCommutative C) : IsMulCommutative (C.map f) := by
  apply Subgroup.le_centralizer_iff_isMulCommutative.mp
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← map_mul, ← map_mul, Subgroup.le_centralizer_iff_isMulCommutative.mpr hc ha _ hb]

section Stabilizer
open Langlands.Endoscopy.Weighted.Unramified
universe v w a b d e l s
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
  {Q : InducedRegular.{a,b,d,0,e,l} F} {q : Q.L.rows.regular} {n : ℕ} {J : Fin n → Type s}
  {V : TwistedUnit Q.R.space} (E : TwistChart U V) (S : SurvivingClasses Q q J)

/-- A rational stabilizer acts through the full centralizer of the
corresponding group element. -/
theorem CentralizerPoint.stabilizer_exp {Y : Space P.D} {u : rationalPoints G}
    (hn : IsTopNilpotent G (Lie.targetMapLinear P.incl F Y))
    (hu : IsLieExponential G (Lie.targetMapLinear P.incl F Y) u)
    {g : rationalPoints P.D} (hg : g ∈ stabilizer (rationalPoints P.D) Y) :
    rationalPoints.map P.incl g ∈ B.centralizer (B.left u P.point) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hf : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  have hfix : B.ad P.point (rationalPoints.map P.incl g) = rationalPoints.map P.incl g := by
    rw [← P.mapEquiv_adjoint, rationalPoints.mapEquiv_apply, ← rationalPoints.map_comp_apply]
    exact congrArg (fun f => rationalPoints.map f g) hf.comp_eq
  have he := ((exponentialNaturality F G).2 (rationalPoints.map P.incl g)
    (Lie.targetMapLinear P.incl F Y)).2 u hu
  change IsLieExponential G (rationalPoints.map P.incl g • Lie.targetMapLinear P.incl F Y) _ at he
  rw [← target_smul, mem_stabilizer_iff.mp hg] at he
  have h := ((localExponential F G T.isConnectedReductive_ambient T.bound).1 _ hn).1.unique he hu
  rw [B.mem_centralizer_iff_ad_eq, B.ad_left]
  change u * B.ad P.point (rationalPoints.map P.incl g) * u⁻¹ = _
  rw [hfix, mul_inv_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul.mp h]

theorem CentralizerPoint.abelian_of_exp {Y : Space P.D} {u : rationalPoints G}
    (hn : IsTopNilpotent G (Lie.targetMapLinear P.incl F Y))
    (hu : IsLieExponential G (Lie.targetMapLinear P.incl F Y) u)
    (z : Σ y, J y) (hz : E.space (B.left u P.point) = S.ϕ z) :
    IsMulCommutative (stabilizer (rationalPoints P.D) Y) := by
  have hc : IsMulCommutative (Q.R.space.centralizer (S.ϕ z)) := by
    rw [← S.map_full]
    exact commute_map _ (Q.abelian q _)
  have hm (g : rationalPoints P.D) (hg : g ∈ stabilizer (rationalPoints P.D) Y) :
      E.ambient (rationalPoints.map P.incl g) ∈ Q.R.space.centralizer (S.ϕ z) := by
    change Q.R.space.conj _ _ = _
    rw [← hz, ← E.conj]
    exact congrArg E.space (P.stabilizer_exp hn hu hg)
  have := P.mono_incl
  apply Subgroup.le_centralizer_iff_isMulCommutative.mp
  intro g hg h hh
  apply (cancel_mono P.incl.hom.hom).mp
  apply E.ambient.injective
  change E.ambient (rationalPoints.map P.incl (h * g)) = E.ambient (rationalPoints.map P.incl (g * h))
  rw [map_mul, map_mul, map_mul, map_mul]
  exact Subgroup.le_centralizer_iff_isMulCommutative.mpr hc (hm g hg) _ (hm h hh)

end Stabilizer

namespace Unramified
open GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  {S : Common K.realization i} (U₁ : K.pairs.Restriction i.val S.source)
  {b : Fin (Nat.card {k // K.pairs.survives k})} (N : Attached S (S.z b))

namespace Attached
local notation "Ω" => SeparableClosure F

/-- The lower representative viewed in the ambient connected centralizer. -/
def vector (q : U₁.Classes) : Space N.point.D :=
  Lie.targetMapLinear (U₁.f ≫ N.large) F (U₁.point q)

theorem vector_exp (q : U₁.Classes) :
    IsTopNilpotent G (Lie.targetMapLinear N.point.incl F (N.vector U₁ q)) ∧
    IsLieExponential G (Lie.targetMapLinear N.point.incl F (N.vector U₁ q))
      (rationalPoints.map m (S.lowerExp U₁ b q)) := by
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  obtain ⟨hn, hexp, hb⟩ := (exponentialNaturality F G).1 D.G m
  have hbound := hb inferInstance T.isClosedSubgroup_hom T.bound
  obtain ⟨hnil, hu⟩ := ((diagramGeometricExp D.G inferInstance).2.2
    T.isConnectedReductive_levi hbound).1 (Lie.targetMapLinear (S.lowerMap U₁ (S.z b)) F
      (U₁.point q)) (S.lowerExp U₁ b q) |>.mp (S.lower_image U₁ b q)
  have h : (U₁.f ≫ N.large) ≫ N.point.incl = S.lowerMap U₁ (S.z b) ≫ m := by
    simp only [large, Common.lowerMap, Category.assoc, N.models.square]
  have he := congrArg (fun k => Lie.targetMapLinear k F (U₁.point q)) h
  simp only [Lie.targetMapLinear_comp (U₁.f ≫ N.large) N.point.incl,
    Lie.targetMapLinear_comp (S.lowerMap U₁ (S.z b)) m, LinearMap.comp_apply] at he
  rw [vector, he]
  exact ⟨hn _ hnil, hexp _ _ hu⟩

theorem vector_abelian (q : U₁.Classes) :
    IsMulCommutative (stabilizer (rationalPoints N.point.D) (N.vector U₁ q)) := by
  obtain ⟨hn, hu⟩ := N.vector_exp U₁ q
  apply N.point.abelian_of_exp E (S.lowerFamily U₁).classes hn hu ⟨b,q⟩
  rw [← S.lower_lift U₁ b q, J.incl, (S.torsionLift b).property, E.left, N.origin]
  rfl

theorem base_abelian : IsMulCommutative (stabilizer (rationalPoints N.point.D)
    (Lie.targetMapLinear (U₁.f ≫ N.large) F U₁.x)) := by
  have hx : LieConjugateOver Ω U₁.x U₁.x := ⟨1, by rw [map_one]; rfl⟩
  obtain ⟨q, g, hg⟩ := U₁.small.covers U₁.x hx
  change g • U₁.point q = U₁.x at hg
  rw [← hg, target_smul, stabilizer_smul_eq_stabilizer_map_conj]
  exact commute_map _ (N.vector_abelian U₁ q)

end Attached

namespace Descent.Covers
attribute [local instance] DiagramFrame.affineS DiagramFrame.affineW DiagramFrame.affineU
variable {R : K.Descent i} (H : R.Covers)
local notation "M₁" => R.placement.lower
local notation "N₀" => H.attached i

theorem base_regular : H.BaseRegular := by
  have : IsAffineHom R.common.source.twist.D.X.hom := R.common.source.red.isAffineHom
  have : Smooth R.common.source.twist.D.X.hom := R.common.source.red.smooth
  have := (N₀).reductive.smooth
  have ht := R.parameter.1
  have hcl := (M₁).split.1.isClosedSubgroup_torusCentralizer _ (M₁).centralizer
  have ht₁ := ht.comp_torusCentralizer (M₁).red _ _ (M₁).centralizer hcl
  obtain ⟨Z, z, hz, hj⟩ := (N₀).large_levi
  have ht₂ := ht₁.comp_torusCentralizer R.common.source.red z _ hj
    (hz.1.isClosedSubgroup_torusCentralizer _ hj)
  rw [Category.assoc] at ht₂
  apply AbelianToral.regular (N₀).reductive
  refine ⟨?_, _, _, ht₂, (K.log.norm.j K.log.Y).toMul, ?_⟩
  · have h (k : {k // K.pairs.survives k}) (N : Attached R.common k) :
        IsMulCommutative (stabilizer (rationalPoints N.point.D)
          (Lie.targetMapLinear ((M₁).f ≫ N.large) F (M₁).x)) := by
      obtain ⟨b, rfl⟩ := R.common.z.surjective k
      exact N.base_abelian (M₁)
    exact h i (N₀)
  · change Lie.targetMapLinear (R.placement.torus ≫ (M₁).f ≫ (N₀).large) F (K.log.norm.j K.log.Y) = _
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, R.placement.parameter_eq]

end Descent.Covers
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
