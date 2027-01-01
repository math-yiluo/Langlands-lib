# Evaluation on regular dual complexes

Let $C$ be the smooth complex category of a locally compact Hausdorff
totally disconnected group $G$. Write $D:C^{\rm op}\to C$ for
[regular Hom](RegularExt.md) and $D^r:C\to C^{\rm op}$ for its `rightOp`.
Let $I$ be the functor taking an object of $C^{\rm op}$ to its injective
resolution up to homotopy. All complexes below have nonnegative cochain
indexing. The terms of $I(X^{\rm op})$ correspond to an ambient
projective resolution $P_\bullet$ of $X$.

## The natural map

`regularRHomDouble` is $K(D^r)\,\mathbf R D$, where $K(D^r)$ applies
$D^r$ termwise on the homotopy category. `regularRHomEvaluation` defines

$$
 K(D^r)\,\mathbf R D \longrightarrow I
$$

on the entire opposite category. In $C$ the arrow in degree $i$ is
$P_i\to D(D(P_i))$, the [evaluation by inversion](RegularEvaluation.md).
Taking opposites reverses these arrows. The indexing uses the image of
each differential under the corresponding functor, with no shift.

The construction identifies two successive termwise applications with
application of the composite, then applies the natural transformation on
resolutions induced by the counit of `regularHomAdjunction`. Applying the
identity functor to a resolution recovers the resolution itself. The two
comparison isomorphisms and the derived counit are natural on all maps.

## Conditions for invertibility

The following implications use `RegularProjectiveDualityStatement`,
the assertion of finite projective duality, as an explicit hypothesis.
The evaluation transformation itself requires no such hypothesis.

* `isIso_regularRHomEvaluation_of_resolution` uses a resolution with
  finitely generated terms. Termwise projective duality gives isomorphisms
  on the terms of this resolution. Mathlib's
  `InjectiveResolution.rightDerivedToHomotopyCategory_app_eq` identifies
  the derived map, via the comparison isomorphisms, with the image of the
  resulting isomorphism of complexes. Consequently the natural map is
  invertible, independently of the chosen resolution.
* `isIso_regularRHomEvaluation` applies this to a
  [finite projective model](RegularResolution.md).
* `exists_regularRHom_projective_model` shows that in this bounded case
  the first dual has a bounded model by finitely generated projectives as
  well. It takes $D(P_\bullet)$, uses projective duality on every term
  and uses preservation of zero objects above the bound. This explains
  why applying $D^r$ termwise again is appropriate on these models.

These constructions implement the reversal of finite projective complexes
from Bernstein, *Representations of p-adic Groups*, notes by Rumelhart,
IV §5.1, pp. 99–100, Definition 32 and the definition of $E^i$. The use
of the smooth part and the resulting evaluation on arbitrary resolutions
extend that calculation. No assertion about concentration in a single
cohomological degree is needed here.
