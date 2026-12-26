# The paired Cartan isomorphism on lifts of paired toral points (proof)

`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.pairedFrame` proves
`PairedFrameStatement` of [NgoRealizationSteps](NgoRealizationSteps.md).

## Definitions and lemmas

Let $k$ be a field, $F = k((t))$ and $K$ the separable closure of $F$.

- `laurentSepAlgebra k` is the $k$-algebra structure on $K$ given by the composite
  $k \to k[[t]] \to F \to K$, the structure used in `toralPointMorphism`.
- `toralPointAlgHom X`, for a toral point $X : X^*(D) \to K$, is the $k$-algebra map
  $\operatorname{Sym}_k(k \otimes X^*(D)) \to K$ sending the linear function of a character $x$
  to $X(x)$ (`toralPointAlgHom_linear`).
- `toralPointMorphism_fst` and `toralPointMorphism_snd` identify the two components of
  `toralPointMorphism X` in the pullback defining the split Cartan space over the disc: the first
  is $\operatorname{Spec}$ of `toralPointAlgHom X`, the second is the structure map of the geometric
  generic point.
- `toralPointAlgHom_comp`: if the residue characteristic satisfies `GoodPrime ψ`, a $k$-algebra
  isomorphism $t$ of the two polynomial rings with `IdentifiesLinear ψ t` satisfies
  `toralPointAlgHom X ∘ t = toralPointAlgHom Y` whenever `PairedPoint ψ X Y`. By `denominator`
  there are $n$ prime to $p$ and an integral map $f$ with $\psi^*(n x) = f(x)$ rationally, so
  $t$ sends the linear function of $n x$ to that of $f(x)$, and `PairedPoint` gives
  $Y(n x) = X(f(x))$. Hence $n \cdot X(t(x)) = n \cdot Y(x)$ in $K$, and $n$ is nonzero in $K$. Two
  algebra maps from the symmetric algebra agreeing on the linear functions of characters are
  equal.

## Proof

Unfold `IsPairedTwistIso ψ M N g h`: there are $t$ and $c$ with `IdentifiesLinear ψ t` such that
$g$ is the twist of the pulled back `cartanIso A B t`. Evaluating the twist condition at the frame
$q$ and the point `toralPointMorphism X` reduces the claim to the equality of
`toralPointMorphism X` followed by the pulled back `cartanIso A B t` with `toralPointMorphism Y`, as
morphisms into a pullback. The second components agree, both being the structure map. The first
components are $\operatorname{Spec}$ of `toralPointAlgHom X ∘ t` and of `toralPointAlgHom Y`, which
agree by `toralPointAlgHom_comp`; the good prime condition is the first part of
`GoodResidueCharacteristic ψ k`.
