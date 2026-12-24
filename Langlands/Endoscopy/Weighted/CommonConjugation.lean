import Langlands.Endoscopy.Weighted.CommonCentralizer
import Langlands.Endoscopy.Weighted.CentralizerConjugation
import Langlands.Endoscopy.Weighted.DiagramOriginalDirection
import Langlands.Endoscopy.Weighted.DiagramReferenceRegular
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt

/-! # Alignment under the corrected conjugator of a common twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i)

local notation "𝔹" => GroupScheme.baseChange (baseMap F Ω)
local notation "i₀" => twistRationalMap F D.G
local notation "W₁" => D₀.model (D₀.z i)

/-- The right correction belongs to the neutral centralizer of the base point. -/
def conjugator (_N : D₀.Attached M₀ E i) : rationalPoints (baseChanged F Ω D.G) :=
  (baseChangeCoeffEquiv F Ω D.G).symm (D₀.t (D₀.z i).val * (W₁).d)

/-- The ambient coordinate is precisely the coordinate of the integral row. -/
theorem coordinate : B.left (i₀ N.point.x) Q.point.twist.origin =
    B.conj (D₀.t (D₀.z i).val)⁻¹ Q.point.twist.base := by
  let q : D₀.Classes := StableOrbit.rationalClass _ _ ⟨1, by
    rw [one_smul]
    exact (GeometricLie.extend Ω D₀.lower.group D₀.x).property⟩
  let Z₁ := D₀.integral.row i q
  have he : E.space N.point.point = E.space (A₀.left (rationalPoints.map f Z₁.k) U₀.origin) :=
    N.origin.trans (N.chart.origin_eq Z₁).symm
  have hk : N.point.x = Z₁.k := by
    apply B₀.levi.injective
    rw [← N.chart.group]
    exact congrArg E.ambient ((A₀.left_bijective U₀.origin).injective (E.space.injective he))
  rw [hk]
  exact Z₁.base

variable {P₀ : CentralizerPoint M₀ (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space)}

theorem conjugates (hp : B.left (i₀ P₀.x) Q.point.twist.origin = Q.point.twist.base) :
    P₀.Conjugates N.point N.conjugator := by
  let y := D₀.t (D₀.z i).val * (W₁).d
  have he : B.left (i₀ N.point.x) Q.point.twist.origin = B.conj y⁻¹ Q.point.twist.base :=
    N.coordinate.trans (W₁).point.symm
  rw [← hp, TwistedSpace.conj, inv_inv, ← B.mul_left, B.commute, B.right_eq_left_ad,
    ← B.mul_left] at he
  have hx := (B.left_bijective Q.point.twist.origin).injective he
  change i₀ N.point.x = y * i₀ P₀.x * (B.ad Q.point.twist.origin) y⁻¹ at hx
  rw [map_inv] at hx
  apply (baseChangeCoeffEquiv F Ω D.G).injective
  rw [map_mul, map_mul, baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_rationalExtend,
    baseChangeCoeffEquiv_rationalExtend, N.chart.action, ← Q.point.twist.originAction]
  unfold conjugator
  rw [MulEquiv.apply_symm_apply]
  exact (eq_mul_inv_iff_mul_eq.mp hx).symm

/-- The automorphism in the integral model of the Levi is conjugation
by this very point after base change. -/
theorem inner : (𝔹).map (W₁).c.hom = (((𝔹).obj D.G).innerIso N.conjugator).hom := by
  have hR : IsConnectedReductive ((𝔹).obj D.G) :=
    connectedReductiveFieldExtensionStatement F Ω D.G D.redG
  have := hR.isAffineHom
  have := hR.smooth
  have : IsReduced ((𝔹).obj D.G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field Ω _ ((𝔹).obj D.G).X.hom
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
      Ω ((𝔹).obj D.G).X)
  intro x
  change rationalPoints.map ((𝔹).map (W₁).c.hom) x =
    rationalPoints.map (((𝔹).obj D.G).innerIso N.conjugator).hom x
  apply (baseChangeCoeffEquiv F Ω D.G).injective
  rw [baseChangeCoeffEquiv_map, (W₁).conjugates, rationalPoints_map_innerIso]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [map_mul, map_mul, map_inv, conjugator, MulEquiv.apply_symm_apply]

/-- Align the large Levi at the original point and at the twist over the
same rational group. Only the ambient comparison is geometric. -/
theorem aligned_large (V₁ : DiagramOriginalDirection Q P₀)
    (hp : B.left (i₀ P₀.x) Q.point.twist.origin = Q.point.twist.base) :
    LeviPreimage.Aligned Ω (A.right.hom ≫ V₁.i) N.large := by
  apply (N.conjugates hp).aligned
  have hs : N.large ≫ N.point.incl = A.right.hom ≫ Q.point.twist.i ≫ (W₁).c.hom ≫ f := by
    unfold large
    rw [Category.assoc, N.models.square, Category.assoc, ← Category.assoc (W₁).q.hom,
      (W₁).square, Category.assoc]
  rw [hs, Category.assoc, V₁.square]
  simp only [Functor.map_comp, Category.assoc, N.inner, innerIso_hom_comp]
  rfl

end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
