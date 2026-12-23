# Reduction of the endoscopic centralizer step

The module `Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReduction` states
`Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionStatement`: the implication

`RegularCentralizerNormalizerStatement → ConjugatingIsoMaximalTorusStatement →
ConjugatingIsoRootsStatement → EndoscopicCentralizerLeTorusStatement`.

The file states the implication and does not prove it.

## The target

`EndoscopicCentralizerLeTorusStatement` (module `Langlands.Endoscopy.TransferFactor.TransportSteps`)
says: for data satisfying `IsQuasiSplitTransferData`, a strongly regular `γ_G` and a choice `c`
satisfying `IsQuasiSplitChoice` for `(γ_H, γ_G)`, the centralizer of `γ_H` in `H(K)` lies in the
image of `T_H(K)`. In Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §1.3 (literature id `langlands-shelstad-1987-definition-transfer-factors`), this is the
remark that `γ_H` is strongly regular in `H` when it is strongly `G`-regular.

## The three hypotheses

- `Langlands.GroupScheme.RegularCentralizerNormalizerStatement` (module
  `Langlands.GroupScheme.Reductive.RegularCentralizerNormalizer`): over a separably closed field,
  a point commuting with a point of a maximal torus at which no root takes the value `1`
  normalizes the torus (Springer–Steinberg, *Conjugacy classes*, II.4.1(a)).
- `ConjugatingIsoMaximalTorusStatement` (module
  `Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximal`): a homomorphism `i : T → G` with
  `IsConjugatingIso d i h e` is a maximal torus.
- `ConjugatingIsoRootsStatement` (module `Langlands.Endoscopy.TransferFactor.ConjugatingIsoRoots`):
  such a conjugation carries the pinned roots and coroots to those of any root datum of `i_K`.

## How the hypotheses give the target

The intended argument over `K`, with `f : T_H → T` the embedding of the choice and `δ_H` the
point with `i_H(δ_H) = γ_H`:

1. `IsQuasiSplitChoice.dualTorus_eq` gives `h`, `e` with `IsConjugatingIso dH c.inclusionH h e`,
   so `c.inclusionH` is a maximal torus. The field `deltaIIITwo` gives dual splittings of the
   endoscopic group for `c.rootDatumH` and for the pinned root datum of `H`; through them the
   transport `y ↦ y ∘ e ∘ f_K` of cocharacters is bijective and carries the pinned coroots of
   `H` to coroots of `c.rootDatumH`.
2. With `ConjugatingIsoRootsStatement` and a count of roots, pulling `c.rootDatumH` back along
   `f_K` gives the root datum of `T_{H,K}` in `H_K` (Mathlib's `RootPairing.ext`). Every root of
   `T_{H,K}` is `β ∘ f_K` for a root `β` of `T_K` in `G_K`, and the reflections correspond, by
   `IsQuasiSplitChoice.rootSubpairing`.
3. `γ_T = f(δ_H)` has centralizer in `T(K)` (`choiceCentralizerLeTorus`, module
   `Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof`). So no root `β` has
   `β(γ_T) = 1`: otherwise a point realizing the reflection in `β` would centralize `γ_T`
   without lying in `T(K)`. Hence no root of `T_{H,K}` takes the value `1` at `δ_H`, and
   `RegularCentralizerNormalizerStatement` puts every `g ∈ H(K)` commuting with `γ_H` in the
   normalizer of `T_{H,K}`.
4. The Weyl group element of such a `g` (`WeylGroupStatement`) fixes `δ_H`. Through step 2 it
   becomes an element of the Weyl group of `T_K` in `G_K` fixing `γ_T`, realized by a point of
   `G(K)` centralizing `γ_T`. That point lies in `T(K)`, so the element is trivial, and `g`
   centralizes `T_{H,K}`, which is its own centralizer (`maximalTorusCentralizer`).
