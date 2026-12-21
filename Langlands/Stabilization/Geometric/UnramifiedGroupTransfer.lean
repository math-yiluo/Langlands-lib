import Langlands.Stabilization.Geometric.UnramifiedLeviTransfer
import Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients

/-!
# Corollary 8.2 of the stable trace formula

J. Arthur, *A stable trace formula I. General expansions* (2002), §8, pp. 107–108. For `M = G`,
the set `𝓔_{G'}(G)` attached to an elliptic endoscopic datum `G'` of `G` has the single element
`G'`, with coefficient `ι_{G'}(G, G') = 1`. For the quasisplit group `G̃'` the set `𝓔_{G̃'}(G̃')`
has the single element `G̃'`. The identity (8.2) then says that the function
`r^G(ℓ) = Σ_k Δ(ℓ, k) r^G(k)` of (8.1) equals `r^{G̃'}(ℓ')` if `V` contains `V_ram(G̃')`, and
vanishes otherwise (`UnramifiedGroupTransferStatement`).

Corollary 8.2 deduces the transfer identity (8.3) `(ḟ_S)' = (f')_S`, where `ḟ_S = f u^V_S` and
`(f')_S` is `f' u'^V_S` if `V ⊇ V_ram(G̃')` and `0` otherwise. The module states it on the stable
bases of `G̃'` (`UnramifiedTransferMatchingStatement`), and `UnramifiedGroupCorollaryStatement`
is the conjunction of the two statements.
-/

noncomputable section

open Langlands.Global

universe u v w u' v' w'

namespace Langlands.Stabilization.Geometric

open Classical in
/-- Proposition 8.1 for `M = G` (STF I, §8, p. 107): if `𝓔_{G'}(G) = {G'}` with coefficient `1`,
if `𝓔_{G̃'}(G̃') = {G̃'}`, and if the datum `G'` has a local model, then
`r^G(ℓ) = r^{G̃'}(ℓ')` when `V ⊇ V_ram(G̃')`, and `r^G(ℓ) = 0` otherwise. -/
def UnramifiedGroupTransferStatement : Prop :=
  ∀ (X : UnramifiedLeviSystem.{u,v,w}) (p : X.Pair) (m : X.Datum p) (e₀ : X.Ext p m),
    (∀ e, e = e₀) → X.coeff p m e₀ = 1 →
    (∀ (h : X.QuasiSplit (X.target p m e₀)) (e : X.Ext _ (X.trivial _ h)), e = X.self _ h) →
    X.LocalModel.{u,v,w,u',v',w'} p m →
    ∀ l : X.datumClasses p m, X.transferred p (X.image p m l) =
      if X.Unramified (X.target p m e₀) then
        X.transferred (X.target p m e₀) (X.stableIncl _ (X.transport p m e₀ l))
      else 0

/-- Corollary 8.2 of STF I, (8.3), on the stable bases: the transfer of `ḟ_S = f u^V_S` to `G̃'`
is `(f')_S`.

Fix bases for `G` and for the quasisplit group `G̃'` on `V` and on `S`, with products indexed as
single basis elements (`I`, `I'`), units `u`, `u'` on `S ∖ V`, and the proposition `unram`
standing for `V ⊇ V_ram(G̃')`. The maps `imageV` and `imageS` send a stable basis element of `G̃'`
to its image in the extended endoscopic basis of `G`, or to nothing for an irrelevant element,
and `ell` is the map `ℓ' ↦ ℓ`. Suppose that

* the image of a product `δ'ℓ'` is the product of the images;
* (8.2) holds for `M = G`: `r^G(ℓ) = r^{G̃'}(ℓ')` if `V ⊇ V_ram(G̃')` and `r^G(ℓ) = 0` otherwise.

Let `f'` be a transfer of `f` on `V`, in the sense that its stable basis values are those of `f`
at the images. Suppose that every stable basis element of `G̃'` on `S` is a product `δ'ℓ'` with
`δ'` stable and `ℓ'` in `L(G̃'^V_S)`, or else that both `f' ⊗ u'` and `f ⊗ u` (at its image) have
value `0` there. Then `(f')_S`, equal to `f' ⊗ u'` if `V ⊇ V_ram(G̃')` and to `0` otherwise, is a
transfer of `f ⊗ u` on `S` in the same sense. -/
def UnramifiedTransferMatchingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {Z' : GlobalCentralTorus H} {ζ' : Z'.Character}
    {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {TV' : GeometricTests ζ' V} {DV' : DistributionBasis ζ' V TV'}
    {TS' : GeometricTests ζ' S} {DS' : DistributionBasis ζ' S TS'}
    {P : GlobalCentralTorus.UnramifiedProduct DV DS} (I : P.Indexed)
    {P' : GlobalCentralTorus.UnramifiedProduct DV' DS'} (I' : P'.Indexed)
    (u : P.tests) (u' : P'.tests) (unram : Prop) [Decidable unram]
    (imageV : DV'.ΔE → Option DV.ΔE) (imageS : DS'.ΔE → Option DS.ΔE)
    (ell : I'.Stable → I.Stable),
    (∀ d' l', imageS (I'.productE d' l') = (imageV d').map fun d => I.productE d (ell l')) →
    (∀ l' ∈ I'.stableClasses, I.stableUnramifiedOrbital u (ell l') =
      if unram then I'.stableUnramifiedOrbital u' l' else 0) →
    ∀ (f : TV.space) (f' : TV'.space),
      (∀ d' ∈ DV'.Δ, DV'.endoscopic d' f' = (imageV d').elim 0 fun d => DV.endoscopic d f) →
      (∀ d ∈ DS'.Δ, (∃ d' ∈ DV'.Δ, ∃ l' ∈ I'.stableClasses, I'.productE d' l' = d) ∨
        (DS'.endoscopic d (P'.tensor f' u') = 0 ∧
          ((imageS d).elim 0 fun e => DS.endoscopic e (P.tensor f u)) = 0)) →
      ∀ d ∈ DS'.Δ, DS'.endoscopic d (if unram then P'.tensor f' u' else 0) =
        (imageS d).elim 0 fun e => DS.endoscopic e (P.tensor f u)

/-- Corollary 8.2 of STF I (§8, pp. 107–108): Proposition 8.1 for `M = G`, together with the
transfer identity (8.3) `(ḟ_S)' = (f')_S` on the stable bases. -/
def UnramifiedGroupCorollaryStatement : Prop :=
  UnramifiedGroupTransferStatement.{u,v,w,u',v',w'} ∧ UnramifiedTransferMatchingStatement.{u}

end Langlands.Stabilization.Geometric
