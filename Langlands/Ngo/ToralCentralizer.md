# Centralizers on the split toral chart

In §1.4, pp. 12–13 of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), the geometric centralizer of a regular
semisimple element is a maximal torus. Lemma 1.4.3 identifies the
centralizer on general tests with the torus obtained from the cameral
cover. `Langlands.Ngo.ToralCentralizerStatement` isolates the containment
needed on the split toral chart where one has chosen the lift itself.

Fix a pinning $p$ with inclusion $i:T\to G$ and assume `GoodCharacteristic`
for its base. Over any commutative $k$-algebra $A$ take a torus tangent
vector $\xi$ and coordinates $x$ satisfying `IsToralTangent`. The condition
that $x$ sends the full root product to a unit puts this test over the
regular semisimple open. `toralVector` is the image $di(\xi)$ in the
actual kernel on dual numbers. The statement says that every $g\in G(A)$
fixing $di(\xi)$ under the adjoint action is the image of an element of
$T(A)$. It includes nonreduced tests. This containment is stated here
without proof. It is the split restriction of the centralizer description,
with the comparison map explicitly given by $i$. In particular it does
not assert descent or the existence of a toral lift of an arbitrary
regular semisimple element over $A$.

The reverse containment `toralVector_fixed` follows by transporting
conjugation through $i$ and using commutativity in $T$ on dual numbers.
Assuming the stated containment, `fixed_iff` gives a unique such element
of the torus since a closed subgroup inclusion is monic. In
`conjugate_iff`, the stabilizer of $\operatorname{Ad}(a)di(\xi)$ consists
of the $g$ for which $a^{-1}ga$ lies in the torus. The proof applies the
representation law first to $a^{-1}ga$ and then to its product on the
left by $a$.

Finally `mem_elementCentralizer_iff` assumes both the containment and
`ToralTangentStatement`. Given $\xi$ over $k$, naturality and uniqueness of
toral coordinates identify the coordinates after any scalar extension
with the composite of $x$ with $k\to A$. This preserves invertibility of
the discriminant. The map $di$ commutes with scalar extension, so the
adjoint characterization of `Lie.elementCentralizer` gives equality of
membership in the element centralizer and the range of $i$ on each
affine test.
