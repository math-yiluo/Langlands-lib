import Langlands.Endoscopy.Weighted.CommonTargetLift
import Langlands.Endoscopy.Weighted.StableCommutatorLift
import Langlands.Endoscopy.Weighted.DiagramMatchingBounds

/-! # Hyperspecial comparison of both extension values -/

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

local instance : IsAffineHom D.H.X.hom := D.redH.isAffineHom

namespace RegularDiagramFibre

/-- A rational element of the derived cover carrying a regular coordinate
    to its geometric conjugate in the same central twist. -/
def stableCorrection (U₀ : RegularDiagramFibre O gamma) (g : D.H.affinePoints 𝔸)
    (hg : Z.RationalH gamma) (hg' : Z.RationalH (MulAut.conj g gamma)) :
    {v : rationalPoints D.Hsc // twistRationalMap F D.H (rationalPoints.map (D.l ≫ D.j) v) * gamma =
      MulAut.conj g gamma} := by
  let a : AlgebraicFundamentalGroup.Choice F D.H :=
    ⟨D.U, D.u, D.maxU, D.Hder, D.Hsc, D.j, D.l, D.coverH⟩
  have hr (w : D.H.affinePoints 𝔸) (hw : Commute w gamma) :
      MulAut.conj U₀.h⁻¹ w ∈ (ambient Ω a).torus.range := by
    apply U₀.right
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have h := (hw.map (MulAut.conj U₀.h⁻¹)).eq
    have cancel (x : D.H.affinePoints 𝔸) :
        MulAut.conj U₀.h⁻¹ (MulAut.conj U₀.h x) = x := by
      rw [map_inv]
      exact (MulAut.conj U₀.h).symm_apply_apply _
    rw [(congrArg (MulAut.conj U₀.h⁻¹) U₀.target).trans (cancel _)] at h
    exact h
  have hc (σ : Ω ≃ₐ[F] Ω) : gamma⁻¹ * σ • gamma ∈ Subgroup.center (D.H.affinePoints 𝔸) := by
    rw [hg, ← Subgroup.mem_center_iff.mp (Z.centerH σ) gamma, inv_mul_cancel_left]
    exact Z.centerH σ
  have hf (σ : Ω ≃ₐ[F] Ω) :
      σ • (g * gamma * g⁻¹ * gamma⁻¹) = g * gamma * g⁻¹ * gamma⁻¹ := by
    change σ • (MulAut.conj g gamma * gamma⁻¹) = MulAut.conj g gamma * gamma⁻¹
    rw [smul_mul', smul_inv', hg', hg, mul_inv_rev, ← mul_assoc, mul_assoc _ (MulAut.conj g gamma),
      ← Subgroup.mem_center_iff.mp (Z.centerH σ) _, mul_inv_cancel_right]
  let l := stableCommutatorLift Ω a g gamma U₀.h⁻¹ hr hc hf
  apply Classical.indefiniteDescription
  obtain ⟨v, hv⟩ := DiagramTorsionCoordinate.exists_rational D.Hsc
    D.coverH.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    l.val l.property.1
  have he : twistRationalMap F D.H (rationalPoints.map (D.l ≫ D.j) v) =
      projection Ω a (twistRationalMap F D.Hsc v) := pointExtend_map _ v
  exact ⟨v, by rw [he, hv, l.property.2, inv_mul_cancel_right]; rfl⟩

end RegularDiagramFibre

namespace DiagramLevi.TargetChart
variable (T : C.TargetChart) (hk : T.KillsCover)

include hk in
/-- Stable conjugation on the regular fibre preserves the lifted value. -/
theorem stable {x y : P.L.X'} (U₀ : RegularDiagramFibre O (C.target x))
    (g : D.H.affinePoints 𝔸) (h : C.target y = MulAut.conj g (C.target x)) :
    P.L.U.target.lift y = P.L.U.target.lift x := by
  let v := U₀.stableCorrection g (C.target_rational _) (h ▸ C.target_rational y)
  have he : y = P.L.Q.left (T.equiv (rationalPoints.map (D.l ≫ D.j) v.val)) x := by
    apply T.injective
    rw [T.left, v.property, h]
  rw [he, P.L.U.target.left, show P.L.U.target.char (T.equiv _) = 1 from hk v.val, one_mul]

include hk in
theorem original (hb : WaldspurgerGroupBound F D.H) {x : P.L.X'}
    (U₀ : RegularDiagramFibre O (C.target x)) {J₀ : DiagramJordan D (C.target x)}
    (V : IntegralRepresentative O J₀)
    (E : DiagramExponentialProduct A r (MulAut.conj V.y (C.target x)) V.J.unipotent)
    (o : P.L.X') (ho : C.target o ∈ unramifiedUnit D.N) :
    P.L.U.target.lift x = P.L.U.target.lift o := by
  obtain ⟨y, hy⟩ := T.exists_target x V.rational
  exact (T.stable hk U₀ V.y hy).symm.trans (T.representative hk hb V E y o hy ho)

end DiagramLevi.TargetChart

namespace CommonTwists.Refined.LeviData
open CoveringLevi SimultaneousTransfer
variable {B₀ : IntegralMatching C M j A r gamma u₀} {D₀ : CommonTwists B₀}
  {i : D₀.Twists} {J : D₀.Refined} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : J.toShift.shifted.PinnedChart T₀} {r₀ : C₁.RootConditions} (D₁ : J.LeviData C₁ r₀ i)
  (level : ∀ k : P.M, k.val ∈ P.R.measure.K → k ∈ P.L.U.source.K)
  (hs : P.L.incl D₁.o ∈ P.R.coset)

include level hs in
theorem source_origin : P.L.U.source.lift M.origin = 1 := by
  obtain ⟨k, hk⟩ := (P.L.P.left_bijective M.origin).2 D₁.o
  obtain ⟨a, ha, he⟩ := hs
  change P.R.space.left a P.R.point = P.L.incl D₁.o at he
  rw [← hk, C.coordinates.incl, M.ambient] at he
  have h := (P.R.space.left_bijective P.R.point).1 he
  have h₀ := D₁.ho
  rw [← hk, P.L.U.source.left, P.L.U.source.trivial _ (level k (h ▸ ha)), one_mul] at h₀
  exact h₀

variable (T : C.TargetChart) (hk : T.KillsCover) (ht : C.target D₁.o' ∈ unramifiedUnit D.N)
  (hb : WaldspurgerGroupBound F D.G) (hb' : WaldspurgerGroupBound F D.H)
  (U₀ : RegularDiagramFibre O (C.target (P.L.q j.val)))
  {J₀ : DiagramJordan D (C.target (P.L.q j.val))} (V : IntegralRepresentative O J₀)
  (hg : gamma = MulAut.conj V.y (C.target (P.L.q j.val))) (hu : u₀ = V.J.unipotent)

include level hs hk ht hb hb' U₀ hg hu in
/-- Under the hyperspecial hypotheses the entire scalar is the relative
    constant of the pinned comparison, even before evaluating that constant. -/
theorem scalar_eq_relative : (D₁.κ : ℂ) = (D₁.V.pinning r₀).relative := by
  have he := B₀.parameter.product
  rw [hg, hu] at he
  have hl (a : rationalPoints D.G) (ha : a ∈ D.M.integralPoints) :
      B₀.levi.equiv a ∈ P.L.U.source.K := by
    apply level
    rw [B₀.levi.equiv_val]
    rw [B₀.levi.intersection] at ha
    exact ha
  rw [D₁.scalar, D₁.source.initial_lift hb hl, D₁.source_origin level hs,
    T.original hk hb' U₀ V he D₁.o' ht, D₁.ho', inv_one, one_mul, Units.val_one, mul_one]

include level hs hk ht hb hb' U₀ hg hu in
theorem one_of_relative (hr : (D₁.V.pinning r₀).relative = 1) : D₁.κ = 1 := by
  apply Units.ext
  exact (D₁.scalar_eq_relative level hs T hk ht hb hb' U₀ V hg hu).trans hr

end CommonTwists.Refined.LeviData
end Langlands.Endoscopy.Weighted.Unramified
