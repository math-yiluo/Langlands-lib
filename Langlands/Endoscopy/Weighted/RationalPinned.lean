import Langlands.Endoscopy.Weighted.PinnedRadical
import Langlands.Endoscopy.Weighted.RationalKostant

/-! # Rational representatives in the pinned unipotent orbit -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open scoped GeometricLie RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace RationalPinned

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {S : Set D.I}
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local instance affineBaseChange : IsAffineHom ((GroupScheme.baseChange
    (algebraBaseMap F (SeparableClosure F))).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F (SeparableClosure F)))
  infer_instance

variable [LocallyOfFiniteType M.X.hom] (π : UnramifiedQuotient F Γ)
    (ρ : Γ →* D.datum.Aut) (P : GaloisPinningData F (SeparableClosure F) M)
    (L : LeviCoordinates P.toSplitPinning D S)

local notation "K" => SeparableClosure F

/-- The integral scalings are constant along Galois orbits of simple roots.
No choice of a proof that the pinning descends enters this condition. -/
def Invariant (c : P.base.support → ℤ) : Prop :=
  ∀ (σ : Gal(K/F)) (a b : P.base.support),
    (P.galoisAction σ).indexEquiv a.val = b.val → c a = c b

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem invariant_one : Invariant P (fun _ => 1) := fun _ _ _ _ => rfl

variable {c : P.base.support → ℤ} (r : KostantRootMaps P.toSplitPinning c)

/-- A rational point of the pinned cell with its coefficient chart,
Galois action on Cartan coordinates and a transporter to the toral vector. -/
def Represents [IsAffineHom P.torus.toGrp.X.hom]
    (y : RationalLie.Space M) (X : ToralPoint D K) : Prop :=
  ∃ z : RegularCartan P.toSplitPinning, z.x = L.coordinates X ∧
    IsUnit (z.x (rootDiscriminant K P.toSplitPinning.rootDatum).val) ∧
    ∃ C : KostantChart (Gal(K/F)) (GeometricLie.Points K M) (Additive (lieKernel M K)) z,
      C.group = (Lie.affineBaseChangeEquiv F K M K).symm ∧
      C.lie = (Lie.kernelBaseChangeLinearEquiv F K M K).symm.toEquiv ∧
      C.cell r (GeometricLie.extend K M y).val ∧
      (∀ σ : Gal(K/F), ∃ z' : RegularCartan P.toSplitPinning,
        C.lie (σ • C.lie.symm z.vector) = z'.vector ∧
        z'.x = L.coordinates (changePoint (ρ (π.proj σ)).weightEquiv (galoisValues σ) X)) ∧
      ∃ g : GeometricLie.Points K M,
        adjoint M K g (GeometricLie.extend K M y).val = Lie.targetMapLinear P.inclusion K
          (Lie.kernelBaseChangeLinearEquiv F K P.torus.toGrp K (Additive.ofMul z.ξ)) ∧
        g⁻¹ • C.lie.symm z.vector = (GeometricLie.extend K M y).val

variable [IsAffineHom P.torus.toGrp.X.hom]

omit [LocallyOfFiniteType M.X.hom] in
/-- The ordinary Kostant representative belongs to the cell for the
principal scaling when the principal grading bound holds. -/
theorem of_kostant (hpin : KostantPinningStatement.{u}) (hbig : KostantBigCellStatement.{u})
    (hk : GoodCharacteristic K P.base) (hc : IsPrincipalExpansion P.toSplitPinning c)
    {X : ToralPoint D K} {y : RationalLie.Space M}
    (h : RationalKostant.Represents π ρ P L y X) : Represents π ρ P L r y X := by
  obtain ⟨z, hz, hu, C, hG, hL, hY, hs, hg⟩ := h
  exact ⟨z, hz, hu, C, hG, hL, IsKostantValue.inPinnedCell hpin hbig hk hc r z hY, hs, hg⟩

/-- A rational point in the same orbit is determined up to rational
Levi conjugacy, even when different root maps realize the same lowering. -/
theorem move [IsAffine M.X.left] (h : PinnedCellStatement.{u})
    (hw : IsUnit (Nat.card P.rootDatum.weylGroup : K)) (hc : ∀ a, IsUnit (c a : K))
    (r' : KostantRootMaps P.toSplitPinning c) (he : r'.lowering = r.lowering)
    {X X' : ToralPoint D K} (hX : toralOrbit S X = toralOrbit S X')
    {y y' : RationalLie.Space M} (hy : Represents π ρ P L r y X)
    (hy' : Represents π ρ P L r' y' X') : ∃ a : rationalPoints M, a • y = y' := by
  obtain ⟨z, hz, -, C, -, hL, hY, -⟩ := hy
  obtain ⟨z', hz', -, C', -, hL', hY', -⟩ := hy'
  obtain ⟨w, hw'⟩ := (L.orbit_iff X' X).mp hX.symm
  refine C.rational_move r h hw hc hY ?_
  unfold KostantChart.cell at hY' ⊢
  rw [he, hL', ← hL] at hY'
  exact (h.translate hw hc r z z' ⟨w, by rw [hz, hz', hw']⟩).mpr hY'

end RationalPinned

/-- A Galois-invariant unit scaling specifies a rational Levi orbit for
each regular parameter. The same rational vector works over the entire
geometric Weyl orbit of toral representatives. -/
def RationalPinnedStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    [IsAffineHom P.torus.toGrp.X.hom] (L : LeviCoordinates P.toSplitPinning D S) : Prop :=
  RationalKostant.Compatible π ρ P L →
    IsUnit (Nat.card P.rootDatum.weylGroup : SeparableClosure F) →
    ∀ c : P.base.support → ℤ, RationalPinned.Invariant P c →
      (∀ a, IsUnit (c a : SeparableClosure F)) →
      Nonempty (KostantRootMaps P.toSplitPinning c) ∧
      ∀ r : KostantRootMaps P.toSplitPinning c,
        (∀ r' : KostantRootMaps P.toSplitPinning c, r'.lowering = r.lowering) ∧
        (∀ σ : Gal(SeparableClosure F/F),
          Lie.baseChangeGaloisEquiv F (SeparableClosure F) M σ r.lowering = r.lowering) ∧
        ∀ b : RegularParameter π ρ S, ∃ y : RationalLie.Space M,
          (∀ X, toralOrbit S X = b.val → RationalPinned.Represents π ρ P L r y X) ∧
          ∀ y' : RationalLie.Space M,
            (∀ X, toralOrbit S X = b.val → RationalPinned.Represents π ρ P L r y' X) →
            ∃ a : rationalPoints M, a • y = y'

end Langlands.Endoscopy.Weighted
