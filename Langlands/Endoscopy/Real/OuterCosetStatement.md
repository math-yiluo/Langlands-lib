# Existence and independence on the inverse component

`Langlands.Endoscopy.Real.OuterCosetStatement` states three algebraic
propositions. Its definitions of the fibres, twists and evaluations are in
[`OuterCoset`](OuterCoset.md). The propositions have the following content
and mathematical motivation.

1. **`ComponentCharacterExtensionStatement`**. Let \(C\) be finite abelian,
   \(A\) a group of order two, and \(q:C\twoheadrightarrow A\) surjective.
   Each \(\eta:\ker q\to\mathbb C^\times\) extends to \(C\). For every two
   extensions \(\rho,\sigma\) there is exactly one character \(\chi\) of
   \(A\) with \(\sigma=(\chi\circ q)\rho\). This is simple transitivity
   of twisting. The existence part is a specialization of
   `Langlands.Topology.exists_complex_character_extension` from
   `Langlands.Topology.ComplexCharacterExtension` along the subgroup
   inclusion. For the second part the ratio \(\sigma/\rho\) is trivial
   on the kernel, so it descends uniquely through the surjection.
2. **`OuterCosetTwistStatement`**. For arbitrary groups \(C,A,G\) and
   maps \(q:C\to A\), \(\alpha:A\to\operatorname{Aut}(G)\) of groups,
   take any kernel character and any representation \(\pi\) of \(G\)
   on a complex module \(V\). Given extensions \(\rho,P\) as above,
   every character \(\chi\) of \(A\) and every \(s\in C\) give
   `SameCosetEvaluations` for \((\rho,P)\) and \((\rho^\chi,P^\chi)\).
   Indeed the factors \(\chi(q(s))\) and \(\chi(q(s^{-1}))\) multiply to
   one. The latter factor is constant on the coset, so the same
   cancellation applies to each linear functional on a single operator
   or a finite linear combination. The inverse convention allows this
   formulation without assuming that \(A\) has exponent two.
3. **`OuterCosetIndependenceStatement`**. Under the hypotheses on
   \(C,A,q,\eta\) of the first assertion, take \(G,\alpha,V,\pi\) as in
   the second. Supply a map \(M\) from component extensions to
   representation extensions with `IsEquivariantMatching M`. Then
   \(\pi\) admits an extension. Given any two component extensions
   \(\rho,\sigma\), a unique \(\chi\) carries \(\rho\) to \(\sigma\) and
   \(M(\rho)\) to \(M(\sigma)\) simultaneously, and the two matched
   pairs have the same evaluations for every \(s\). The intended
   deduction takes the image of a character extension under \(M\),
   then uses simple transitivity, equivariance and simultaneous
   cancellation. For a bijection this covers every representation
   extension by taking its preimage. Without surjectivity the conclusion
   compares just the matched pairs.

These are statement definitions. The [sign example](OuterCosetExample.md)
checks their specialization. No analytic test-function integral, distribution
character, centralizer computation or packet correspondence is asserted.

## Sources

* Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–197,
  especially (5) and (6) on p. 196 and the component argument on p. 197
  (`agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
  The first statement isolates the abelian extension step and records
  also the uniqueness of the twisting character. The others extract
  the algebraic cancellation underlying independence in (6).
* Kaletha–Mezo, §5.2, (5.2.5), pp. 33–36, and §6.1, (6.1.1), p. 38
  (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
  `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
  The general fibres in (5.2.5) use constituents. Equivariance on
  the fixed extension models is an explicit hypothesis here. Evaluating
  the one-dimensional dual at \(s^{-1}\) gives the weight at \(s\).
