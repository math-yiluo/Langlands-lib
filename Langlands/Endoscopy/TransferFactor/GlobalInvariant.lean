import Langlands.Stabilization.Elliptic.AdelicTorusDuality
import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.GroupScheme.LocalGroupIso
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.Endoscopy.Data.CorootRestriction

/-! # Geometric adelic images and the single-torus invariant of LS §6.3 -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
    (G G₀ : GroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

/-- The inner twist toward the quasi-split form, with one simply connected cover
and a common choice of lifts of the inner discrepancies for all maximal tori. -/
structure LiftedTwist where
  reductive : IsConnectedReductive G
  quasiSplit : IsQuasiSplit G₀
  derived : GroupScheme (Spec (CommRingCat.of F))
  cover : GroupScheme (Spec (CommRingCat.of F))
  derivedInclusion : derived ⟶ G₀
  covering : cover ⟶ derived
  isCover : IsSimplyConnectedDerivedCover derivedInclusion covering
  ψ : LocalGroupIso G G₀ ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))
  u : Γ → Lie.AffinePoints cover K
  realizes : ∀ (σ : Γ) (x : Lie.AffinePoints G K),
    let g := cover.affinePointsTarget (covering ≫ derivedInclusion) (CommAlgCat.of F K) (u σ)
    ψ.toFun (𝟙 _) (Lie.affineMap G σ.toAlgHom x) =
      g * Lie.affineMap G₀ σ.toAlgHom (ψ.toFun (𝟙 _) x) * g⁻¹

variable {F G G₀} (p : LiftedTwist F G G₀)

/-- An embedded maximal torus in the quasi-split form. -/
structure Maximal (F : Type) [Field F] (G₀ : GroupScheme (Spec (CommRingCat.of F))) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ G₀
  maximal : IsMaximalTorus i

variable (a : Maximal F G₀)

/-- Use the same covering for the two preimage tori in LS §3.4. -/
abbrev LiftedTwist.choice : AlgebraicFundamentalGroup.Choice F G₀ :=
  ⟨a.T, a.i, a.maximal, p.derived, p.cover, p.derivedInclusion, p.covering, p.isCover⟩

/-- Evaluate the twist after extending the adelic point to the geometric adeles. -/
def LiftedTwist.twistedPoint : AdelicGroupPoints F G →* OverAdeles F G₀ :=
  let incl := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : K →ₐ[F] B)).op
  (p.ψ.toFun incl).toMonoidHom.comp (TensorGaloisPoint.extend F K (Adeles F) G)

/-- The homomorphism on geometric adelic points of the cover. -/
abbrev LiftedTwist.coverMap : OverAdeles F p.cover →* OverAdeles F G₀ :=
  p.cover.affinePointsTarget (p.covering ≫ p.derivedInclusion) (CommAlgCat.of F B)

/-- The rational image of the endoscopic torus point in the quasi-split group. -/
abbrev Maximal.point : Lie.AffinePoints a.T.toGrp F →* Lie.AffinePoints G₀ F :=
  GroupScheme.affinePointsTarget a.T.toGrp a.i (CommAlgCat.of F F)

variable (γT : Lie.AffinePoints a.T.toGrp F) (δ : AdelicGroupPoints F G)

/-- Geometric conjugation to the prescribed torus point, LS §6.3 after (6.3.1). -/
def ConjugatesTo (h : OverAdeles F p.cover) : Prop :=
  p.coverMap h * p.twistedPoint δ * (p.coverMap h)⁻¹ =
    geometricDiagonal F G₀ (GaloisPoint.extend F K G₀ (a.point γT))

/-- The geometric adelic image criterion, for use with strongly regular elements. -/
def IsAdelicImageAt : Prop := ∃ h, ConjugatesTo p a γT δ h

/-- The cochain `h u(σ) σ(h)⁻¹` with values in the covering group. -/
def LiftedTwist.cochain (h : OverAdeles F p.cover) (σ : Γ) : OverAdeles F p.cover :=
  h * geometricDiagonal F p.cover (p.u σ) *
    (TensorGaloisPoint.conjugate F K (Adeles F) p.cover σ h)⁻¹

/-- The class `μ_T` obtained by projecting the cochain modulo diagonal points. -/
def HasMuT (y : TorusAdeleH1 F (p.choice a).scTorus) : Prop :=
  ∃ (h : OverAdeles F p.cover)
    (z : TwistedConjugacy.Cocycle Γ (TorusAdeleQuotient F (p.choice a).scTorus))
    (hz : IsLocallyConstant z.val),
    ConjugatesTo p a γT δ h ∧ lcClass z hz = y ∧
      ∀ σ, ∃ t : OverAdeles F (p.choice a).scTorus.toGrp,
        GroupScheme.affinePointsTarget (p.choice a).scTorus.toGrp (p.choice a).scInclusion
          (CommAlgCat.of F B) t = p.cochain h σ ∧
        QuotientGroup.mk' (geometricDiagonal F (p.choice a).scTorus.toGrp).range t = z.val σ

/-- `d` at a fixed admissible embedding, in terms of the endoscopic element on the
full dual torus and its invariant restriction to the dual of the preimage torus. -/
def HasDValueAt (sT : Multiplicative ((p.choice a).lattice K) →* ℂˣ) (d : ℂˣ) : Prop :=
  ∃ (y : TorusAdeleH1 F (p.choice a).scTorus)
    (κ : fixedDual (geometricAction F (p.choice a).scTorus)),
    HasMuT p a γT δ y ∧ κ.val = scRestriction F K (p.choice a) sT ∧
      HasAdelicTorusValue F (p.choice a).scTorus y κ d

end Langlands.Endoscopy.TransferFactor.Global
