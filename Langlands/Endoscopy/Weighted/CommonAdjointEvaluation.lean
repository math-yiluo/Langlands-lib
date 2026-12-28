import Langlands.Endoscopy.Weighted.CommonAdjointProjection

/-! # Recovering the pinned factor from the absolute group formula -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

namespace UnramifiedCoefficient
variable {G H X Z : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {P : TwistedSpace G X} {Q : TwistedSpace H Z} {D : Type*} {ω : G →* ℂˣ}
  (U : UnramifiedCoefficient P Q D ω)

private theorem cancel_lifts (s d e b c p : ℂˣ) (n : ℂ) (hn : n ≠ 0)
    (h : (s : ℂ) * (d : ℂ) * (e : ℂ) / (b : ℂ) * n⁻¹ =
      (s : ℂ) * ((c * (b⁻¹ * e * p⁻¹) : ℂˣ) : ℂ) * n⁻¹) : d = c * p⁻¹ := by
  have h₁ := mul_right_cancel₀ (inv_ne_zero hn) h
  apply Units.ext
  apply mul_right_cancel₀ e.ne_zero
  apply mul_left_cancel₀ s.ne_zero
  rw [← mul_assoc]
  refine ((div_eq_iff b.ne_zero).mp h₁).trans ?_
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- Cancel the coefficient scale, reciprocal component index and both lifts. -/
theorem adjoint_of_formula {k : D} {δ : Z} {γ : X} (hk : U.diagram k δ γ) (c p : ℂˣ)
    (h : U.value δ γ = (U.scale : ℂ) *
      ((c * ((U.target.lift δ)⁻¹ * U.source.lift γ * p⁻¹) : ℂˣ) : ℂ) *
      (((U.neutral (P.ad γ)).relIndex (P.centralizer γ) : ℂ)⁻¹)) :
    U.adjointFactor k (P.ad γ) = c * p⁻¹ :=
  cancel_lifts U.scale _ (U.source.lift γ) (U.target.lift δ) _ _ _
    (Nat.cast_ne_zero.mpr (U.index_spec _ _ _ hk).2) ((U.formula k δ γ hk).symm.trans h)

end UnramifiedCoefficient
end Langlands.Endoscopy.Weighted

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

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof

open CoveringLevi SimultaneousTransfer

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (r₀ : C₁.RootConditions) (i : D₀.Twists)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace FullTorus
variable {J C₁ i} (V : J.FullTorus C₁ i) (r₀ : C₁.RootConditions)
local notation "E₀" => V.pinning r₀
local notation "R₀" => C₁.matchedRoots r₀

/-- The group coefficient in the coordinates of a conjugated pinning.
The torus, root arguments and dual datum are fixed. The point of the
pinning must realize the rational adjoint action. -/
def GroupFormula : Prop :=
  ∀ (x : P.L.X), (∃ k, P.L.U.diagram k (P.L.q j.val) x) →
    ∀ (t : PinnedTorus (E₀).C (E₀).B (E₀).π) (u : (E₀).J), (E₀).t.Transport t u →
      (E₀).B.left (t.ad t.ν) t.e = (E₀).B.conj ((E₀).π u)⁻¹
        ((E₀).B.left ((E₀).t.ad (E₀).t.ν) (E₀).t.e) →
      (∀ a, V.data.ad (C.coordinates.f (P.L.P.ad x a)) =
        (E₀).B.ad ((E₀).B.left (t.ad t.ν) t.e) (V.data.ad (C.coordinates.f a))) →
      P.L.U.value (P.L.q j.val) x = (P.L.U.scale : ℂ) *
        (mwAbsolute (E₀).Q t (E₀).Z (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g))
          ((R₀).q.regular (R₀).m.regular) (P.L.U.target.lift (P.L.q j.val))
          (P.L.U.source.lift x) : ℂ) *
        (((P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x) : ℂ)⁻¹)

/-- In particular the pinning transported by the upper group gives the
required adjoint evaluation, for any diagram at the given rational pair. -/
theorem reads (h : V.GroupFormula r₀) (P₁ : V.Projection) :
    ClassDescent.ReadsPinned (P := P) (j := j) (E₀).orbit (E₀).t (E₀).i (E₀).Q (E₀).Z (E₀).ct
      (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g))
      ((R₀).q.regular (R₀).m.regular) P₁.point := by
  intro k x hk g hg
  apply P.L.U.adjoint_of_formula hk
  apply h x ⟨k,hk⟩ _ ((E₀).i.incl g.val) ((E₀).i.pinAt_transport (E₀).ct g)
    ((E₀).i.pinAt_point (E₀).ct g)
  intro a
  exact (P₁.action x a).trans (congrArg (fun y => (E₀).B.ad y (V.data.ad (C.coordinates.f a))) hg)

end FullTorus
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
