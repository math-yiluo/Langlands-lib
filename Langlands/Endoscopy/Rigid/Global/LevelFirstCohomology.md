# Degree one at a finite level of the rigid band

The groups in `LevelFirst` give a cochain presentation of the principal map
in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, §3.5, Lemma 3.5.3. We use the resolution and conventions of
`AdelicComplex` and `LimOneComparison`. We retain representatives in the source
so that a crossed homomorphism can be restricted to subgroups of the absolute
Galois group.

At a fixed level $i$ write $\Gamma=\operatorname{Gal}(\bar F/F)$,
$\bar A=\bar F\otimes_F\mathbb A_F$, and $f:T_i\to U_i$ for the isogeny
in the resolution of $P_i$. All coefficient groups carry the discrete topology.
The group `globalZ` consists of the continuous maps $z:\Gamma\to P_i(\bar F)$
with $z(\sigma\tau)=z(\sigma)\,\sigma z(\tau)$. The group `adelicZ`
consists of pairs $(t,u)$ with $t$ a continuous crossed homomorphism into
$T_i(\bar A)$ and $u\in U_i(\bar A)$ satisfying
$\sigma u=f(t(\sigma))u$. Both are subgroups under pointwise operations by
commutativity and equivariance. The functions `ofCocycle` and `toCocycle`
change between the subgroup and the record `AdelicComplex.LevelOneCocycle`.

The differential `boundary` sends $a\in T_i(\bar A)$ to
$(\sigma\mapsto \sigma a/a,f(a))$. The crossed homomorphism identity follows
by cancellation, and equivariance of $f$ gives the second cocycle identity.
The quotient `adelicH` by this image is the degree-one hypercohomology group.
The projection `cls` is surjective. By `cls_eq`, two cocycles have equal
classes exactly when their quotient is a single `boundary`.

The principal embedding $j:P_i(\bar F)\to T_i(\bar A)$ gives `embedZ`
by $z\mapsto(j\circ z,1)$ since $f\circ j$ is trivial. Its composition with
`cls` is `compare`. The transitions on both components commute with $f$ and
with the Galois action, hence send a boundary to the boundary of the projected
point (`downZ_boundary`). They therefore induce `downH` on the quotient.
The pointwise compatibility of $j$ with transition proves `downH_compare`.
