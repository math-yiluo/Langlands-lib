# Connected transport between special apartments

`Langlands.Geometry.Building.PrasadSpecialApartmentStatement` is a local-field
version of Prasad, *A new approach to unramified descent in Bruhat–Tits
theory*, Theorem 3.1 (pp. 19–20), with the model convention of §1.14 and
fixed apartments of §2.13.

## Data and conventions

Let $G$ be connected reductive over a nonarchimedean local field $F$ and
$K$ its maximal unramified extension `inertiaFixedField F`. Use the two
special tori of `PrasadUnramifiedStableChambersStatement`. Thus $T,T'$ are
closed commutative subgroups containing possibly different maximal
$F$-split tori by given factorizations. Their extensions to $K$ are maximal
split tori of $G_K$. Take a point $t\in G(K)$ and an isomorphism
$e:T_K\simeq T'_K$ realizing conjugation by $t$ on these inclusions.

Use the first torus with KP apartment data $D$ stable under coefficient
automorphisms, the maximal unramified integer valuation, centralizer
data $C$ with `IntegerValuation.IsOmegaCompatible` and connected
reductivity of $G_K$. Write $B$ and $A$ for the resulting `buildingData`
and `semilinearData` of `UnramifiedBuildingDescent`, $U$ for the apartment
image and $Y$ for the fixed locus of $\operatorname{Aut}(K/F)$ on this
reduced building. The second apartment in these coordinates is $tU$.
Use any `UnramifiedZeroDatum` $E$ for $G_K$. Such data can be formed from
a simply connected derived cover by `UnramifiedZeroDatum.ofDerivedCover`.

Let $\Omega$ be a nonempty subset of the first apartment in chart
coordinates, bounded above under all real affine functions, with
$\sigma\Omega=\Omega$ for every coefficient automorphism. Its image must
lie in $tU$. The individual points need not be fixed by Galois.

## Conclusion

There is a `RelativeComponentModelData` $M$ over $\mathcal O_F$ and a proof
that the apartment centralizer is a torus, with

$$
 M^\circ(\mathcal O_F)=\operatorname{res}^{-1}
 \left(\bigcap_{x\in\Omega}G(K)_{x,0}\right),
 \qquad \operatorname{res}:G(F)\longrightarrow G(K).
$$

The groups on the right are `B.moyPrasad` at depth zero. For some
$g\in M^\circ(\mathcal O_F)$ its image $r=\operatorname{res}(g)$ is in
`E.zeroPoints`, fixes $U\cap tU$ pointwise, and satisfies

$$
 rU=tU,\qquad r(U\cap Y)=tU\cap Y.
$$

Conjugation by $r$ induces an isomorphism $T_K\simeq T'_K$ respecting the
inclusions. Moreover $g$ centralizes every map of a split $F$-torus to $G$
that factors through both inclusions. Centralization means equality of
group-scheme morphisms after composition with the inner automorphism.

Prasad works with the semisimple group after passing to the derived group
at the start of §3. Here the action is on the reduced building of $G_K$.
The proof uses its zero subgroup and keeps the neutral model distinct from
the full model, as in `PrasadStableSubsetStatement`. Fixing the entire
intersection and centralizing all the common split tori at once strengthen
the pointwise requirement on $\Omega$. The separate `PrasadRationalStatement`
concerns rational building data, including the finite set and apartment–alcove
conclusions and the role of the simply connected image.
