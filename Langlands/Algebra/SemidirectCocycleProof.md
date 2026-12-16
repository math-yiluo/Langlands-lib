# Coordinates and uniqueness of transfer by a cocycle

`Langlands.SemidirectCocycle.transfer_spec` proves `TransferStatement` from
[Change of action by a nonabelian cocycle](SemidirectCocycle.md). The group
calculation comes from Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 1.9.1, pp. 18–19, especially the diagram on p. 19
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The uniqueness and injectivity assertions follow from this calculation for
arbitrary groups. The construction of the lift and the comparison of actions
on the torus in the endoscopic setting are separate from this result.

Write $\theta(a)=(w(a),o(a))$ in $W\rtimes_\varphi\Omega$. Suppose
$i\colon U\to W$ intertwines the given $\Gamma$-action on $U$ with the
conjugation action through $\theta$. By definition, `transfer θ i h` applies
$i$ on the normal factor and then `untwist θ`, so its coordinates are
$$f(u,a)=(i(u)w(a),a).$$
At $a=1$ the homomorphism law gives $\theta(1)=1$, hence the restriction
of $f$ to the normal factor is $i$ under the canonical inclusions.

The map `ambient θ` keeps the first coordinate and applies $o$ to the second.
The proof checks both coordinates of
$$\operatorname{ambient}_\theta(f(u,a))=(i(u)w(a),o(a))=(i(u),1)\theta(a).$$
If another homomorphism $g$ has this ambient image, taking first coordinates
gives equality of the first coordinates of $g(u,a)$ and $f(u,a)$. The
quotient condition gives equality of their second coordinates even when $o$
has a kernel. Extensionality for semidirect products and homomorphisms now
gives $g=f$.

If $f$ is injective, its restriction and injectivity of the source inclusion
`inl` give injectivity of $i$. Conversely, $f(u,a)=f(v,b)$ implies $a=b$.
Substituting this equality in the first coordinate and cancelling $w(b)$
on the right gives $i(u)=i(v)$. Injectivity of $i$ then gives $u=v$.
