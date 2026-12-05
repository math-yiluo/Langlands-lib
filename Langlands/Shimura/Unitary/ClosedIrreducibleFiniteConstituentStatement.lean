import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement

/-! # Uniqueness of the local constituents of a closed irreducible summand of `L²`

Let `G` be a connected reductive group scheme over a number field `F` and `T` a closed
irreducible `G(𝔸_F)`-subrepresentation of the canonical `L²([G])`, where
`[G] = (A_G G(F))\G(𝔸_F)` and `A_G` is the image in `G(𝔸_F)` of the positive real points of the
chosen split component of `Res_{F/ℚ} G`; the action is right translation
(`Langlands.Global.RestrictionSplitCentre.canonicalL2RightAction`). This file states that at a
finite place `v` of `F`, any two irreducible admissible representations of `G(F_v)` that embed
`G(F_v)`-equivariantly into `T` are isomorphic
(`ClosedIrreducibleFiniteConstituentUniquenessStatement`). In the notation of the Library these
are two finite constituents (`IsFiniteConstituent`) of `T` at `v`.

This is the uniqueness of the local component `T_v` in the factorization `T = ⊗'_w T_w` of an
irreducible unitary representation of the adelic group, which Clozel uses for the summand `T₀`
of the unitary group (*Représentations galoisiennes associées aux représentations automorphes
autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §4–§5). The file states the result and does
not prove it. See `ClosedIrreducibleFiniteConstituentStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

/-- **Uniqueness of finite constituents of a closed irreducible summand of `L²`.** For a group
scheme `G` over a number field `F` and every closed irreducible subrepresentation `T` of the
canonical `L²([G])`, `[G] = (A_G G(F))\G(𝔸_F)` with `A_G` the image in `G(𝔸_F)` of the positive
real points of the chosen split component of `Res_{F/ℚ} G`, under right translation (for the
published hypotheses `hCST` on central split tori and `hG` that `G` is connected reductive), at
every finite place `v` of `F` any two finite constituents `τ`, `τ'` of `T` at `v` (irreducible
admissible representations of `G(F_v)` with an injective `G(F_v)`-intertwining map into `T`)
are isomorphic. -/
def ClosedIrreducibleFiniteConstituentUniquenessStatement (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : Prop :=
  ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)
    (T : Subrepresentation (canonicalL2RightAction F G hCST hG)),
    IsClosedIrreducible T →
    ∀ (v : Langlands.Global.FinitePlace F) (X X' : ModuleCat.{0} ℂ)
      (τ : Representation ℂ (PlaceGroupPoints F G (.inr v)) X)
      (τ' : Representation ℂ (PlaceGroupPoints F G (.inr v)) X'),
      IsFiniteConstituent T.toRepresentation v X τ →
      IsFiniteConstituent T.toRepresentation v X' τ' →
      Nonempty (τ.Equiv τ')

end Langlands.Shimura.HarrisClozel
