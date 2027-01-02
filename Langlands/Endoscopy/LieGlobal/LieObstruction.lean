import Langlands.Endoscopy.LieGlobal.LieLocalization
import Langlands.Stabilization.Elliptic.GlobalObstruction

/-! # The rational orbit test by the adelic Lie obstruction -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global GroupScheme Stabilization.Elliptic LocalDuality

section

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  (r : RegularDatum k G) (X : Additive (lieKernel G (AlgebraicClosure k)))
  (Y : Additive (lieKernel G (Adeles k)))

local notation "K" => AlgebraicClosure k

/-- The first class of an adelic Lie vector. The derived element carries the
adelic vector back to the geometric base. Invert the class of the torsor
with inverse right action to use the order of factors in §10.2. -/
def HasLieFirstClass (y : TorusAdeleH1 k r.a.scTorus) : Prop :=
  ∃ (g : OverAdeles k r.D)
    (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure k/k) (TorusAdeleQuotient k r.a.scTorus))
    (hz : IsLocallyConstant z.val),
    CarriesToAdelicLie X Y (r.derivedImage g)⁻¹ ∧ (lcClass z hz)⁻¹ = y ∧
    ∀ σ, ∃ (h : Lie.AffinePoints r.D K) (t : OverAdeles k r.a.scTorus.toGrp),
      r.IsDiscrepancy σ h ∧
      r.transport t = r.derivedImage (g * (TensorGaloisPoint.conjugate k K (Adeles k) r.D σ g)⁻¹ *
        geometricDiagonal k r.D h) ∧
      QuotientGroup.mk' (geometricDiagonal k r.a.scTorus.toGrp).range t = z.val σ

/-- Tate–Nakayama evaluation of the Lie class on the Kottwitz group. -/
def HasLieObstruction (χ : kottwitzGroup r.a →* ℂˣ) : Prop :=
  ∃ y, HasLieFirstClass r X Y y ∧
    ∀ κ : kottwitzGroup r.a, HasAdelicTorusValue k r.a.scTorus y κ.val (χ κ)

end

/-- Existence of the first class, invariance of the obstruction character,
and the rational image indicator as an average over κ. -/
def LieObstructionStatement : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (r : RegularDatum k G), r.IsRegularElliptic →
    ∀ (X : Additive (lieKernel G (AlgebraicClosure k))), StableLiePair X r.geometricPoint →
    Finite (kottwitzGroup r.a) ∧
    ∀ Y, (∃ g, CarriesToAdelicLie X Y g) →
      (∃! y, HasLieFirstClass r X Y y) ∧ (∃! χ, HasLieObstruction r X Y χ) ∧
      ∀ χ, HasLieObstruction r X Y χ →
        (∀ u : AdelicGroupPoints k G, HasLieObstruction r X (adjoint G (Adeles k) u Y) χ) ∧
        (χ = 1 ↔ InLieLocalization X Y) ∧
        ∀ [Fintype (kottwitzGroup r.a)],
          (Fintype.card (kottwitzGroup r.a) : ℂ)⁻¹ * (∑ κ, (χ κ : ℂ)) =
            {Z | InLieLocalization X Z}.indicator (fun _ => (1 : ℂ)) Y

end Langlands.Endoscopy.LieGlobal
