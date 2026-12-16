# The closed locus of numerator ideals

Let $X\to S$ be a scheme over a locally Noetherian base. Suppose that
$J$ and $J^2$ cut out finite relative effective Cartier divisors locally
of finite presentation over $S$. For affine $S$, `exists_numeratorParameter`
constructs a separated, quasi-compact, locally finitely presented scheme
representing ideals $I$ on $X_T$ such that

$$ J_T\subseteq I,\qquad I^2\subseteq J_T I,\qquad
   V(I)\to T\text{ is flat and locally of finite presentation}. $$

Here $J_T$ is the extension of $J$ and $T\to S$ is arbitrary. This is
expressed by `NumeratorParameter`, using `IsFlatNumeratorIdeal` to include
also the Cartier and flatness properties of the denominator. The quadratic
condition comes from closure of the fractional ideal $I/J_T$ under
multiplication, interpreted locally by dividing by an equation of $J_T$.
The correspondence with bounded maps is proved in `Blowup`.

The construction starts with `exists_divisorParameter`, which imposes all
but the quadratic condition. Work over this parameter, writing $I$ for its
universal ideal and $K$ for the extended denominator. Then $K^2\subseteq KI$,
so $V(KI)$ is closed in the finite family $V(K^2)$. It is flat by
`flat_product`. Hence `closed_inclusion_locus` cuts out $I^2\subseteq KI$
by a closed immersion. Extension of ideals commutes with multiplication
and powers, so `DivisorParameter.closed_numerator` gives this factorization
criterion for every change of parameter.

Pull back the universal ideal to that closed scheme. A classifying map for
a numerator ideal factors through the closed immersion by the criterion,
and the factorization is unique since a closed immersion is monic. Local
Noetherianity of the first parameter gives local finite presentation of
the closed immersion. Separatedness and quasi-compactness are preserved by
composition. These steps apply over any locally Noetherian base equipped
with a `DivisorParameter`.
