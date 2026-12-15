# Extension and simple transitivity for component characters

`Langlands.Endoscopy.Real.componentCharacterExtension` proves
[`ComponentCharacterExtensionStatement`](OuterCosetStatement.md). This isolates
the component-character argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, pp. 196–197 (`agikms-2410-13504-v3-pdf`). It also identifies
the unique character relating any two extensions.

Let \(q:C\twoheadrightarrow A\) be the given surjection from a finite abelian
group to a group of order two, and put \(K=\ker q\). Apply
[`Langlands.Topology.exists_complex_character_extension`](../../Topology/ComplexCharacterExtension.md)
to the injective inclusion \(K\hookrightarrow C\) and the character
\(\eta:K\to\mathbb C^\times\). The resulting character of \(C\) and the
proof of its restriction to \(K\) form an element of `ComponentExtension q η`.

For two extensions \(\rho,\sigma\), evaluating their common restriction on
\(x\in K\) gives \(\sigma(x)/\rho(x)=1\). Thus \(r=\sigma/\rho\) belongs to
the domain of `MonoidHom.liftOfSurjective`, the equivalence from characters
of \(C\) trivial on \(K\) to characters of \(A\). Its inverse is pullback
along \(q\). By the [definition of the twist](OuterCoset.md),
\[
  \rho^\chi=\sigma
  \quad\Longleftrightarrow\quad (\chi\circ q)\rho=\sigma
  \quad\Longleftrightarrow\quad \chi\circ q=r.
\]
The image of \(r\) under the equivalence therefore carries \(\rho\) to
\(\sigma\). Injectivity of the inverse gives uniqueness. The proof uses
commutativity of \(C\) for extension and surjectivity of \(q\) for descent.
Neither step needs the cardinality assumptions or an abelian group instance
on \(A\).
