# Detecting the dimension drop by fixed affine flags

`SpringerFlagDimensionStatement` gives a conditional form of the argument
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition
3.7.1 and its proof, printed pp. 46–47. It deduces
`NonregularDimensionDropStatement` from two geometric assertions. They
are stated here in terms of fields of definition.

Work over an algebraic closure $K$ of the finite ground field. Use the
split pinned group, good characteristic, adjoint action, characteristic
map, Kostant section and generically regular semisimple disc parameter of
`NonregularDimensionDropStatement`. The pinning determines the positive
Borel $B$ via `principalBorelHom` (see `principalBorelIdentification`).

For an extension $\Omega/K$, `SpringerFlag.loops` evaluates to
$G(\Omega((t)))$. The predicate `FixedAbove` tests that $g$ represents
the given affine Springer point $x$ and that the inverse translate of
the Kostant element extends over the disc with special value in
$\operatorname{Lie}(B)$. The special value uses the constant coefficient
map and the Lie vector scheme. `SameFlag` says that $g^{-1}h$ is the
restriction of a positive loop with special value in $B$. Thus flags
are compared modulo the Iwahori subgroup on the right. `OnSection` and
`ByIntegral` express the two tests before specifying the residue
conditions.

* `FixedFlagBoundStatement` asks that every such fixed flag over an
  algebraically closed $\Omega$ admit a representative over an
  intermediate field $E$ with
  $\operatorname{trdeg}_K E\leq\delta$, where $\delta$ is the invariant
  normalization defect `lieDefectDimension`. The representative must
  itself be fixed. The bound is the generic point consequence needed
  from the dimension calculation for the Iwahori fibre in Ngô's
  argument. A point on a finite type stage of dimension at most
  $\delta$ has residue field of transcendence degree at most $\delta$.
  Passing to its algebraic closure inside $\Omega$ preserves this bound
  and allows geometric loop representatives.
* `NonregularMovingFlagStatement` asks that over each nonregular
  $R$-point there exist an algebraically closed extension $\Omega$ and a
  fixed flag above the extended point that cannot be represented over
  any intermediate field algebraic over the specified copy of $R$.
  This expresses the consequence of the classical Springer fibre
  having dimension at least one used on p. 47. Over an algebraic
  closure of $R$ one would take a generic point of a positive-dimensional
  component and then extend its residue field to an algebraic closure.

These two statements isolate geometric inputs. The implication concerns
the dimension of the complement measured on all monic integral affine
families. A field of definition for a flag above the generic point of
such a family must contain a copy of its fraction field. The moving
flag then forces at least one additional transcendence degree.
