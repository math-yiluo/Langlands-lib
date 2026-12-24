# Torus points killed by the simple roots are central

The module `Langlands.Endoscopy.Cover.PinnedTorusCentral` proves that, for a split pinning `p` of
a group scheme `G` over a field `k`, a rational point `t` of the torus of `p` with `α(t) = 1` for
every simple root `α` is central in the rational points of `G`. This is one inclusion of the
description of the centre of a split connected reductive group as the common kernel of the roots
on a maximal torus (every root is an integral combination of simple roots). Here it is obtained
from the rigidity of pinned automorphisms, not from the structure of root groups.

## Declarations

- `characterValue_constantPoint_eq_characterValues`: for a rational point `t` of a torus `T` over
  `k` and a character `χ`, the value `Lie.characterValue χ` at the point of `T` over the
  `k`-algebra `k` obtained from `t` is `characterValues t χ`. The proof writes the character
  composed with `t` as `gmBasePoint c` for the unit `c = characterValues t χ` and applies
  `affinePointsEquiv_constantPoint_gmBasePoint`.
- `SplitPinning.inclusion_comp_innerIso_torusPoint`: conjugation by the image in `G` of a
  rational torus point restricts to the identity on the torus,
  `p.inclusion ≫ (G.innerIso n).hom = p.inclusion`. It is checked on points with
  `hom_ext_points`: by `comp_innerIso_hom` and `constantPoint_comp`, conjugation of a torus point
  by `t` is the image of a conjugate in the commutative torus, which is the point itself.
- `SplitPinning.commute_of_simpleRoot_characterValues_eq_one`: if
  `characterValues t (α_a) = 1` for every simple `a`, then
  `rationalPoints.map p.inclusion t` commutes with every `g : rationalPoints G`.

## Proof of `commute_of_simpleRoot_characterValues_eq_one`

Let `n` be the image of `t` in `G` and `σ = G.innerIso n`. By
`inclusion_comp_innerIso_torusPoint`, `σ` is the identity on the torus. Each simple-root vector
`p.pinning.rootVector a` lies in the weight space of `α_a` (`RootPinning.rootVector_mem`), so by
`Langlands.Endoscopy.SimultaneousTransfer.targetMapLinear_innerIso_torusPoint` the differential of
`σ` multiplies it by the value of `α_a` at `t`, which is `characterValues t (α_a) = 1` by
`characterValue_constantPoint_eq_characterValues`. The rigidity of pinned automorphisms
(`pinnedAutomorphismRigidity`: an automorphism of `G` that is the identity on the pinned torus
and fixes every simple-root vector is the identity) gives `σ = Iso.refl G`. Evaluating on `g` with
`comp_innerIso_hom` and `constantPoint_self` gives `n * g * n⁻¹ = g`.
