# Étale torsion of smooth commutative group schemes

Let `G : Grp (Over S)` be a commutative group scheme and `n` a natural number. The module
`Langlands.GroupScheme.SmoothTorsionEtale` proves that the torsion subgroup scheme
`GroupScheme.torsion G n` is étale over `S` when `G` is smooth over `S` and `n` is
invertible in `Γ(S, ⊤)`.

## Contents

- `torsion_locallyOfFinitePresentation_of_smooth`: if `G` is locally of finite
  presentation over `S`, so is its `n`-torsion. The torsion is the pullback of the unit
  section along multiplication by `n` (`torsion_isPullback_scheme`). The unit section is
  locally of finite presentation because its composite with `G ⟶ S` is the identity.
- `exists_torsion_lift_iff_pow`: a point `x` of `G` factors through the torsion inclusion
  `torsionι G n` exactly when `x ^ n = 1`. This is the existence half of
  `existsUnique_torsion_lift_iff`.
- `torsion_etale_of_smooth`: if `G` is smooth over `S` and `n` is invertible on `S`, the
  `n`-torsion is étale over `S`.

## Proof of étaleness

The proof is the one of `torsion_etale` in `Langlands.AbelianScheme.TorsionFiniteEtale`,
which uses only smoothness of the group. Étaleness is checked on affine charts
(`HasRingHomProperty.iff_exists_appLE`). Around a point of the torsion, choose an affine
open `S₀` of the base, affine opens of `G` containing the image of the point under the
inclusion and under the unit, and an affine open `V` of the torsion mapping into both.
The algebra of `V` is of finite presentation over `Γ(S, S₀)` by the first lemma. It is
formally étale by `TorsionChart.formallyEtale`. That result reduces formal étaleness to
unique lifting of torsion points along square-zero thickenings. Lifting exists by
smoothness of `G`. Uniqueness holds because `n` is invertible, so it acts bijectively on
infinitesimal kernels.

## Provenance

This is the classical fact that multiplication by an integer invertible on the base is
étale on a smooth commutative group scheme, so its kernel is étale. In SGA 7 I,
Exposé IX, Lemme 2.2.1 shows that the `ℓ^ν`-torsion of the open subgroup `A^o` of the
Néron model with connected fibres is quasi-finite, separated and flat. For `ℓ` different
from the residue characteristic, 2.2.4 uses that the finite parts of these torsion schemes
are finite étale. Source: transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, 2.2.1–2.2.4. The
module generalizes the argument of `Langlands.AbelianScheme.TorsionFiniteEtale` from
abelian schemes to smooth commutative group schemes. Finiteness is not claimed: the
torsion of a Néron model need not be finite.
