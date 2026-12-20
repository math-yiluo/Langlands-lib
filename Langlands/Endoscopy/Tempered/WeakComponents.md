# Component sets in the three weak comparisons

`WeakGlobalization.WeakComponentsStatement` describes the index set and its
Levi coordinates. Use the [sign presentations](WeakPacket.md) for a simple
ambient datum and the residual classical factor of a Levi. The dimensions
and multiplicities on both sides of localization are the same. General
linear factors add no components. In this notation `G` and `M` are the
global presentations, `U` and `L` their distinguished local counterparts.

## The index set

`Signs.Pattern` records the multiplicity spaces. `Signs.X` is the subtype
of the ambient component group specified by `InSum`.

* In the regular case, all blocks are good, with multiplicities one or two,
  including at least one double. On each double, regularity requires the
  reflection of its one-dimensional torus. Its determinant bit is one.
  The lift of the prescribed local point must satisfy all these conditions
  together, including the determinant constraint in `raw`. If there is no
  such lift the regular set is empty. This treats the regularity requirement
  in Arthur (6.4.1) separately from the multiplicity pattern.
* For one opposite-type double, its symplectic multiplicity group contributes
  no sign. For one good triple, its orthogonal multiplicity group contributes
  the determinant, which survives on the remaining single copy in the Levi.
  All other blocks in either case are good singles. The comparison uses
  **every** component in both exceptional cases. This follows the indexing
  in Arthur (4.5.16), including when applying (6.4.2), and in Mok (5.7.23)
  and (7.4.6). An elliptic regularity condition in these cases would lose
  the terms needed for isolation.

## Localization and translation

`Signs.Comparison` asks for linear identifications compatible with both
projections and for injective Levi maps compatible with these identifications.
The residual sign vectors are ambient vectors with the even multiplicity
coordinates zero. The dimension functional restricts unchanged. Both scalar
vectors also agree, since passing from $m_i$ to $m_i\bmod 2$ leaves their bits
unchanged. Thus inclusion induces an injection after the scalar relations.
The same description gives the commutative square at the distinguished
place. The linear equivalence on the ambient groups carries the prescribed
subset bijectively to its local version.

For any prescribed local component $x$ in that subset, let $x_0$ be its
global preimage. Two simultaneous reflections have the same bits on all
doubles. Their difference therefore comes from the Levi. Conversely adding
an arbitrary Levi component to $x_0$ leaves the double bits unchanged. The
same two implications hold in the exceptional cases since every ambient
sign vector then comes from the Levi. Consequently translation yields an
equivalence `e` from the global summation set to the global Levi group,
sending $x_0$ to zero. Its formula also holds after localization.

In a restricted comparison one can take `X G c` as the common component
index and `e.toEmbedding` for evaluating the Levi characters. The
localization equivalence reindexes a finite sum for each global test and
does not change the test set. The statement only supplies the component
calculation. The trace identities, the selection of a local component,
and the identification of the sign presentations with actual centralizers
remain inputs to the application.

## Sources

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  pp. 207–212 (4.5.11), (4.5.12), (4.5.16), pp. 320–322 Proposition 6.3.1(i),
  pp. 330–331 (6.4.1)–(6.4.2).
* C. P. Mok, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  p. 137 (5.7.23), p. 198 (7.3.5), pp. 201–203 (7.4.1)–(7.4.6),
  Proposition 7.4.1 and Remark 7.4.2.
