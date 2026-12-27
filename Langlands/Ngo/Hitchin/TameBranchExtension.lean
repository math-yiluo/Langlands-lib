import Langlands.Ngo.Hitchin.TameSheetLoop

noncomputable section
universe u v w t e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.LocalField.TameLaurent
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A loop in the neutral fixed group extends to the disc if its character
on one clopen tame branch is neutral in the cyclic lattice description. -/
def TameBranchExtensionStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Z : Over (Spec (.of k))} (p : Z ⟶ X)
    {H : CommGroupScheme X.left} {D : NeutralKernel.Support (X := X) H} {v₀ : D.bad}
    (d : D.Disc v₀) {J K V : CommGroupScheme X.left} (E : UnitRestriction p.left J)
    {G : Type v} [Group G] [Fintype G] (τ : G →* Aut (Over.mk p.left))
    {O : X.left.Opens} [Etale (p.left ∣_ O)], DeckTransitive τ O →
    ∀ {I : Type w} [Fintype I] (U : PowerCoordinates J K I)
      {L : Type t} {M : Type u} {N : Type e} [AddCommGroup M] [AddCommGroup N]
      [Module.Free ℤ M] (b : Module.Basis I ℤ N) (R : RootDatum L M N)
      (ρ : Representation ℤ G N) (C : PowerCoordinates K V G)
      (B : C.NeutralNorm (E.inducedAction τ U b ρ))
      (y : Z.left), IsClosed {y} →
    ∀ (h : G) (s : Module.End ℤ M), (orderOf h : k) ≠ 0 → s ^ orderOf h = 1 →
      (∀ g, (τ g).asIso.hom.left y = y → g ∈ Subgroup.zpowers h) →
      (∀ x n, R.toPerfPair (s x) (ρ h n) = R.toPerfPair x n) →
    ∀ {F : Type u} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
      [IsScalarTower (PowerSeries k) (LaurentSeries k) F] [FiniteDimensional (LaurentSeries k) F]
      (c : Coordinates k F) (ζ : kˣ) (σ : F ≃ₐ[LaurentSeries k] F), IsGenerator c ζ σ →
    let A := integralClosure (PowerSeries k) F
    ∀ [IsLocalRing A] (m : Spec (.of A) ⟶ Z.left)
      (hm : m ≫ p.left = Spec.algebraMap (PowerSeries k) A ≫ d.p)
      [IsOpenImmersion (pullback.lift (Spec.algebraMap (PowerSeries k) A) m hm.symm)]
      [IsClosedImmersion (pullback.lift (Spec.algebraMap (PowerSeries k) A) m hm.symm)],
      m (IsLocalRing.closedPoint A) = y →
    let T := Over.mk (Spec.algebraMap (PowerSeries k) F ≫ d.p)
    let r := (Scheme.ΓSpecIso (.of F)).hom.hom
    Set.range T.hom ⊆ (O : Set X.left) →
    ∀ (l : T ⟶ Over.mk p.left) (f : T ⟶ d.overlap) (β : T ⟶ T),
      l.left = Spec.algebraMap A F ≫ m → f.left = Spec.algebraMap (LaurentSeries k) F →
      β ≫ f = f → β ≫ l = l ≫ (τ h⁻¹).asIso.hom → (∀ z, r (β.left.appTop z) = σ (r z)) →
    ∀ z : d.loops B.fixed.group, tameNeutral c s (d.loopCharacter E U b R l f r B.inc z) →
      ∃ t, z = sectionLoop (d.model B.fixed.group) t

end Langlands.Ngo.Hitchin
