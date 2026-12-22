import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.TorusLocalization
import Langlands.Endoscopy.TransferFactor.GlobalEmbedding

/-! # Finite-place comparisons with the local relative factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Local

variable {M K : Type} [Field M] [Field K] [Algebra M K] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [IsSepClosure M K]
    {V : Type} [Group V] [TopologicalSpace V] {L : TwistedMatrixLGroup V}
    {aL : V → ComplexGL L.n} (D : EndoscopicDatum L aL)
    {G G₀ H : GroupScheme (Spec (CommRingCat.of M))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    (q : V →* Gal(K/M)) (a₀ : AlgebraicFundamentalGroup.Choice M G₀) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData M K a₀.cover)
    (dG : GaloisPinningData M K G₀) (dH : GaloisPinningData M K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily M K V) (art : Subgroup V → V → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : V → ComplexGL L.n)
    (v : AbsoluteValue M ℝ) (ψ : Lie.AffinePoints G K ≃* Lie.AffinePoints G₀ K)
    (u : Gal(K/M) → Lie.AffinePoints a₀.cover K)
    (γH : Lie.AffinePoints H M) (δ : Lie.AffinePoints G M)
    (γH' : Lie.AffinePoints H M) (δ' : Lie.AffinePoints G M)

/-- The three pieces come from the same choices in the local relative factor.
The reference pair is second. -/
def HasLocalPieces (A B : ℂ) (z : ℂˣ) : Prop :=
  ∃ (c c' : QuasiSplitChoice M K L G₀ H) (U : CommGroupScheme (Spec (CommRingCat.of M)))
    (left : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ⟶ U)
    (right : (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus ⟶ U),
    IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' δ δ' c c' left right ∧
    A = deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ∧
    B = deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c' ∧
    z = deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
      c.inclusionH c'.inclusionH c.embedding c'.embedding left right ψ u δ δ' c.image
      c'.image c.sT c'.sT

theorem relative_of_pieces {A B : ℂ} {z : ℂˣ}
    (h : HasLocalPieces D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u γH δ γH' δ' A B z) :
    IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH δ γH' δ' (A / B * (z : ℂ)) := by
  obtain ⟨c, c', U, l, r, hc, rfl, rfl, rfl⟩ := h
  exact ⟨c, c', U, l, r, hc, rfl⟩

end Local

variable {F : Type} [Field F] [NumberField F]

/-- At a place, use the base changed group and its rational points. -/
abbrev atGroup (G : GroupScheme (Spec (CommRingCat.of F))) (v : Places F) :=
  (Langlands.GroupScheme.baseChange (algebraBaseMap F (Completion F v))).obj G

def atPoint (G : GroupScheme (Spec (CommRingCat.of F))) (v : Places F)
    (δ : AdelicGroupPoints F G) : Lie.AffinePoints (atGroup G v) (Completion F v) :=
  (Lie.affineBaseChangeEquiv F (Completion F v) G (Completion F v)).symm
    (Lie.affineMap G (placeProjection F v) δ)

universe u

variable {G G₀ H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type u} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (E : TransferData F G₀ H W Wv)

/-- LS §6.4 at a finite place with the localized endoscopic datum. The three
numbers are the current quasi-split part, reference part and relative pairing. -/
def IsFiniteComparison (i : Embeddings F) (w : FinitePlace F)
    (γH : Lie.AffinePoints H F) (δ : AdelicGroupPoints F G)
    (γH' : Lie.AffinePoints H F) (δ' : Lie.AffinePoints G F)
    (A B : ℂ) (z : ℂˣ) : Prop :=
  let v : Places F := .inr w
  let M := Completion F v
  letI : ValuativeRel M := finiteVal w
  letI : IsNonarchimedeanLocalField M := finiteLocal w
  letI : CharZero M := finiteChar w
  let K := AlgebraicClosure M
  let J := atGroup G₀ v
  let I := atGroup H v
  let V := Wv v
  ∃ (_ : IsAffineHom J.X.hom) (_ : IsAffineHom I.X.hom)
    (_ : LocallyOfFiniteType J.X.hom) (_ : LocallyOfFiniteType I.X.hom)
    (q : V →* Gal(K/M)) (a₀ : AlgebraicFundamentalGroup.Choice M J)
    (_ : IsAffineHom a₀.cover.X.hom) (_ : LocallyOfFiniteType a₀.cover.X.hom)
    (dsc : GaloisPinningData M K a₀.cover) (dG : GaloisPinningData M K J)
    (dH : GaloisPinningData M K I)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily M K V) (art : Subgroup V → V → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL E.L.n) (s₀ sH : V → ComplexGL E.L.n)
    (ψ : Lie.AffinePoints (atGroup G v) K ≃* Lie.AffinePoints J K)
    (u : Gal(K/M) → Lie.AffinePoints a₀.cover K),
    (∀ t, Langlands.Galois.decompositionMonoidHom M (i v) (q t) = E.q (E.loc v t)) ∧
    HasLocalPieces (E.D.localizeStandard v) q a₀ dsc dG dH ℓ pair art jH s₀ sH
      (completionAbs F v) ψ u
      (atPoint H v (diagonal F H γH)) (atPoint G v δ)
      (atPoint H v (diagonal F H γH')) (atPoint G v (diagonal F G δ')) A B z

end Langlands.Endoscopy.TransferFactor.Global
