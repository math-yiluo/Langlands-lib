import Langlands.Ngo.Hitchin.TameSheetLoop
import Langlands.Ngo.Hitchin.NeutralDivision

/-! # Neutrality of loop characters on integral sections -/

noncomputable section
universe u v w t e
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open MarkedModification Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Langlands.LocalField.TameLaurent
open scoped HenselianComponents
attribute [local instance] smoothModel affineModel

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {H : CommGroupScheme X.left} {D : Support (X := X) H} {v₀ : D.bad} (d : D.Disc v₀)
  {J K : CommGroupScheme X.left} {Z : Scheme.{u}} {p : Z ⟶ X.left}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type t} {M : Type u} {N : Type e} [AddCommGroup M] [AddCommGroup N]
  (E : UnitRestriction p J) (τ : G →* Aut (Over.mk p)) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (R : RootDatum L M N) (ρ : Representation ℤ G N)
  {T : Over X.left} (l : T ⟶ Over.mk p) (f : T ⟶ d.overlap)
  {F : Type u} [Field F] (r : Γ(T.left, ⊤) →+* F)
  [IsAlgClosed k] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
  [FiniteDimensional (LaurentSeries k) F] [Module.Free ℤ M]
  {c : Coordinates k F} {ζ : kˣ} {σ : F ≃ₐ[LaurentSeries k] F}

/-- Rotation on a sheet makes evaluation on the disc a homomorphism into the
    tame torus. Division in the reduction kernel then detects neutral loops. -/
theorem neutral_on_sheet [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (div : NeutralDivisionStatement.{u,u,u})
    (rot : SheetRotationStatement.{u,v,w,t,e})
    (β : T ⟶ T) (h : G) (s : Module.End ℤ M)
    {n : ℕ} (hn : (n : k) ≠ 0) (hs : s ^ n = 1) (hσ : IsGenerator c ζ σ)
    (hf : β ≫ f = f) (hl : β ≫ l = l ≫ (τ h⁻¹).asIso.hom)
    (hp : ∀ x n, R.toPerfPair (s x) (ρ h n) = R.toPerfPair x n)
    (hβ : ∀ z, r (β.left.appTop z) = σ (r z))
    (κ : H ⟶ K) (hκ : ∀ g, κ ≫ (E.inducedAction τ U b ρ g).asHom = κ) :
    letI := discResidue k
    ∀ x, reductionComponent k (d.model H) x = 1 →
      tameNeutral c s (d.loopCharacter E U b R l f r κ (sectionLoop (d.model H) x)) := by
  let _ := discResidue k
  intro x hx
  have he := (rot E τ U b R ρ l f β h s hf hl hp).2.1
  let ev := (d.loopCharacter E U b R l f r κ).comp (sectionLoop (d.model H))
  let H' := (CommGroupScheme.baseChange d.p).obj H
  have : Smooth H'.X.hom := smoothModel d
  have : IsAffineHom H'.X.hom := affineModel d
  have : HenselianLocalRing (PowerSeries k) := by
    have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      infer_instance
    constructor
    intro f hf x hx hu
    exact HenselianRing.is_henselian f hf x hx (hu.map _)
  suffices hh : ∀ y, ev y ∈ tameTorus s σ from
    (div (R := PowerSeries k) (k := k) PowerSeries.constantCoeff_surj H' x hx).2 hn hs hσ ev hh
  intro y m
  let z := d.loopPoint H (sectionLoop (d.model H) y) ≫ (CommGroupScheme.groupHom κ).hom.hom
  have hfix (g : G) : z ≫
      (CommGroupScheme.groupHom (E.inducedAction τ U b ρ g).asHom).hom.hom = z := by
    unfold z
    rw [← comp_groupHom_comp, hκ]
  have hm (a : Γ(T.left, ⊤)ˣ) : Units.map r.toMonoidHom
      (Units.map β.left.appTop.hom.toMonoidHom a) =
      Units.map σ.toMonoidHom (Units.map r.toMonoidHom a) := Units.ext (hβ a.val)
  exact (congrArg (Units.map r.toMonoidHom) (he z hfix m)).trans (hm _)

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
