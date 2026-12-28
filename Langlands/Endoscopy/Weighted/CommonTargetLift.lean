import Langlands.Endoscopy.Weighted.CommonLeviLifts
import Langlands.Endoscopy.Weighted.IntegralRepresentative
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.DiagramLeviRealizationProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof

/-! # Endoscopic lift at an integral Jordan representative -/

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
set_option maxHeartbeats 2200000

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

namespace DiagramLevi

/-- Compatibility of the endoscopic coordinate with rational translations
and the hyperspecial model. -/
structure TargetChart (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O) where
  equiv : rationalPoints D.H ≃* P.L.M'
  left : ∀ a x, C.target (P.L.Q.left (equiv a) x) = twistRationalMap F D.H a * C.target x
  level : ∀ a ∈ D.N.integralPoints, equiv a ∈ P.L.U.target.K

namespace TargetChart
variable (T : TargetChart C)
local instance : IsAffineHom D.H.X.hom := D.redH.isAffineHom

/-- Pull the character of the target lift back to the endoscopic group. -/
def char : rationalPoints D.H →* ℂˣ := P.L.U.target.char.comp T.equiv.toMonoidHom

/-- Triviality on the rational points of the specified simply connected cover. -/
def KillsCover : Prop :=
  ∀ v : rationalPoints D.Hsc, T.char (rationalPoints.map (D.l ≫ D.j) v) = 1

include T in
theorem exists_target (o : P.L.X') {x : D.H.affinePoints 𝔸} (hx : Z.RationalH x) :
    ∃ q, C.target q = x := by
  have hc (σ : Ω ≃ₐ[F] Ω) : σ • (x * (C.target o)⁻¹) = x * (C.target o)⁻¹ := by
    rw [smul_mul', smul_inv', hx, C.target_rational o, mul_inv_rev, ← mul_assoc,
      mul_assoc _ x, ← Subgroup.mem_center_iff.mp (Z.centerH σ) _, mul_inv_cancel_right]
  obtain ⟨a, ha⟩ := DiagramTorsionCoordinate.exists_rational D.H D.redH _ hc
  exact ⟨P.L.Q.left (T.equiv a) o, by rw [T.left, ha, inv_mul_cancel_right]⟩

include T in
theorem injective : Function.Injective C.target := by
  intro x y h
  obtain ⟨g, rfl⟩ := (P.L.Q.left_bijective y).2 x
  obtain ⟨a, rfl⟩ := T.equiv.surjective g
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  rw [T.left, mul_eq_right] at h
  have ha := LeviRealization.twistRationalMap_injective D.H (h.trans (map_one _).symm)
  rw [ha, map_one]
  exact P.L.Q.one_left _

include T in
theorem integral (x o : P.L.X') (hx : C.target x ∈ unramifiedUnit D.N)
    (ho : C.target o ∈ unramifiedUnit D.N) :
    P.L.U.target.lift x = P.L.U.target.lift o := by
  obtain ⟨g, rfl⟩ := (P.L.Q.left_bijective o).2 x
  obtain ⟨a, rfl⟩ := T.equiv.surjective g
  rw [T.left] at hx
  have ha := (unramifiedUnit D.N).mul_mem hx ((unramifiedUnit D.N).inv_mem ho)
  rw [mul_inv_cancel_right] at ha
  have h := (DiagramTorsionCoordinate.mem_integralPoints_iff D.H D.redH D.N D.redN a).mpr ha
  rw [P.L.U.target.left, P.L.U.target.trivial _ (T.level _ h), one_mul]

variable (hk : T.KillsCover) (hb : WaldspurgerGroupBound F D.H)

include hk hb in
theorem exponential (E : DiagramExponentialProduct A r gamma u₀) :
    T.char (rationalPoints.map (A.left.hom ≫ Q.pair.k) E.u) = 1 := by
  have := D.coverH.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  exact CoverDifferential.character_exponential D.coverH D.N D.redN hb
    (E.nilpotent.map (A.left.hom ≫ Q.pair.k)) (E.logarithm.map (A.left.hom ≫ Q.pair.k))
    T.char (fun a ha => P.L.U.target.trivial _ (T.level _ ha)) hk

include hk hb in
/-- The conjugate with integral torsion part has the value at any integral origin. -/
theorem representative {δ : D.H.affinePoints 𝔸} {J₀ : DiagramJordan D δ}
    (V : IntegralRepresentative O J₀)
    (E : DiagramExponentialProduct A r (MulAut.conj V.y δ) V.J.unipotent)
    (x o : P.L.X') (hx : C.target x = MulAut.conj V.y δ) (ho : C.target o ∈ unramifiedUnit D.N) :
    P.L.U.target.lift x = P.L.U.target.lift o := by
  obtain ⟨t, ht⟩ := T.exists_target o (V.J.rational_part V.rational)
  have hxt : x = P.L.Q.left (T.equiv (rationalPoints.map (A.left.hom ≫ Q.pair.k) E.u)) t := by
    apply T.injective
    rw [hx, T.left, E.displacement, ht]
    exact V.J.product
  rw [hxt, P.L.U.target.left, T.integral t o (ht.symm ▸ V.unit) ho,
    show P.L.U.target.char (T.equiv _) = 1 from T.exponential hk hb E, one_mul]

end TargetChart
end DiagramLevi
end Langlands.Endoscopy.Weighted.Unramified
