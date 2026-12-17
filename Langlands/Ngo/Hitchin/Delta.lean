import Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect
import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.SplitCameral
import Langlands.Ngo.Hitchin.SplitAction
import Langlands.Ngo.DeltaStrata
import Langlands.Ngo.Local.CameralArc

/-!
# The invariant `δ_a` on the generically regular open

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollaire 4.9.4 (printed p. 70) and the
opening paragraph of §5.6 (printed p. 100). Over the generically regular open of a parameter
scheme, the cameral curve is pulled back to the splitting cover of the outer form. The semidirect
product of the abstract Weyl group with the outer group acts on this split cameral family, and
`δ_a` is the fibrewise equivariant normalization defect with coefficients in the toral Lie algebra.
-/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- For the Weyl group of a root datum acting on its character lattice, `dualLatticeAction` is the
contragredient action `Local.lieAction` on the toral Lie algebra `Local.toralLie`. -/
theorem dualLatticeAction_characterAction (K : Type u) [Field K] {ι : Type v} {M : Type w}
    {N : Type z} [AddCommGroup M] [AddCommGroup N] (R : RootDatum ι M N) :
    dualLatticeAction K (Local.characterAction R) = Local.lieAction K R :=
  rfl

variable {B : Scheme.{u}} (X : Over B) [Smooth X.hom] {A : Over B} {T C : Over X.left}
  (rs : C.left.Opens) (a : Parameter X C A)
  {Wₛ : GroupScheme X.left} (ρ : SchemeAction Wₛ T) (π : T ⟶ C) (hπ : ρ.IsInvariant π)
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  (P : Over X.left) (F : DeckSections P Wₛ φ)

/-- The split cameral curve over the generically regular open `U`, as a scheme over `U`. -/
abbrev splitCameralFamily : Over (regularBase X rs a).left :=
  Over.mk ((splitCameralCover X P π (regularParameter X rs a)).hom ≫
    projection X (regularBase X rs a))

/-- The action of `W ⋊ D` on the split cameral curve over the generically regular open: the
action `DeckSections.action` of the deck sections pulled back to the curve family, viewed over
the open itself. -/
def splitCameralFamilyAction :
    SemidirectProduct W D φ →* Aut (splitCameralFamily X rs a π P) :=
  ((Over.map (projection X (regularBase X rs a))).mapAut
      (splitCameralCover X P π (regularParameter X rs a))).comp
    ((F.pullback (family X (regularBase X rs a)).hom).action
      (cameralAction X (regularParameter X rs a) ρ π hπ))

variable {L : Type z} [AddCommGroup L] (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L))

/-- Ngô's invariant `δ_a` (Corollaire 4.9.4) at every geometric point `a` of the generically
regular open: the dimension of `(𝔱 ⊗ H⁰(X̃_a, ξ_* 𝒪_{X̃♭_a} / 𝒪_{X̃_a}))^{W ⋊ D}` for the
split cameral curve `X̃_a` at `a`, its normalization `ξ`, and `𝔱` the dual of `K ⊗_ℤ L` with the
contragredient of `κ`. For a quasi-split group, `L` is the character lattice of the torus and
`κ` is the action of the Weyl group composed with the pinned action of the outer group. -/
def cameralDelta : GeometricDeltaFunction (regularBase X rs a).left :=
  fun K _ _ b => fibrewiseNormalizationDefect _ (splitCameralFamilyAction X rs a ρ π hπ P F) κ K b

end Langlands.Ngo.Hitchin
