# Affine lines in the Lie algebra

The module `Langlands.Ngo.LieLine` provides the affine line over a field
\(k\) and the lines \(c\mapsto t+cv\) in the Lie algebra of a group scheme
\(G\) over \(k\). The module `Langlands.Ngo.RegularCentralizerDegeneration`
uses them to deform the principal nilpotent.

## Definitions

- `LieLine.lineBase k` is the affine line over \(k\). It is the spectrum of
  the polynomial algebra \(k[X]\), as a scheme over \(\operatorname{Spec}k\).
- `LieLine.parameter c` is the rational point of the affine line at the
  scalar \(c\in k\). It is induced by the evaluation map
  \(k[X]\to k\), \(X\mapsto c\).
- `LieLine.family t v`, for Lie algebra vectors \(t\) and \(v\) over \(k\),
  is the morphism from the affine line to the Lie algebra scheme
  `Lie.vectorScheme G`. It is induced by the algebra map
  `PrincipalToralInvariants.line t v`. That map restricts a polynomial
  function on the Lie algebra to the line \(t+Xv\).

## Results

- `smooth_lineBase`: the structure morphism of the affine line is smooth.
  Its coordinate algebra \(k[X]\) is smooth over \(k\).
- `parameter_family`: the composite of `parameter c` and `family t v` is the
  point `Lie.vectorPoints G k (t + c • v)`. The proof composes the two
  algebra maps. It then applies `PrincipalToralInvariants.eval_line`, which
  states that specializing \(X\) to \(c\) after restriction to the line is
  evaluation at \(t+cv\).
- `dense`: let \(k\) be infinite and let \(P\) be a property of scalars that
  holds outside a finite set. Then every nonempty open \(U\) of the affine
  line contains the point `parameter c` for some \(c\) satisfying \(P\). The
  basic opens \(D(f)\) form a basis of the topology of
  \(\operatorname{Spec}k[X]\). So \(U\) contains a nonempty basic open
  \(D(f)\), and the polynomial \(f\) is nonzero. A nonzero polynomial has
  only finitely many roots (`Polynomial.eventually_eval_ne_zero_cofinite`).
  Since \(k\) is infinite, some \(c\) is neither a root of \(f\) nor excluded
  by \(P\). The point `parameter c` corresponds to the maximal ideal
  \((X-c)\). It lies in \(D(f)\) because \(f(c)\neq 0\).

## Provenance

These are standard facts about the affine line over a field. They are
formulated here for the degeneration argument in
`Langlands.Ngo.RegularCentralizerDegeneration`.
