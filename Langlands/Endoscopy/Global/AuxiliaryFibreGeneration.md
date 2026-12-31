# Generation from the two maps on dual tori

`AuxiliaryDualFibre.compatibleOfOnTori` constructs `AuxiliaryRatio.CompatibleLifts`
for two maps to the Weil form of a dual model on the fibre product. It takes
continuity, injectivity, compatibility with the Weil projections, agreement
on the original dual group, and generation by this image and the centre.
Given `OnTori` for both projections, it derives the second generation property
`generate_aux`. The maps and the model are inputs.

This is a consequence of the pullback defining `AuxiliaryFibreProduct.fibre`
and the dual model axioms. The argument also gives `center_factor` for a
pullback of group schemes over a number field with connected reductive upper
left group and the displayed dual models and maps.

## The central elements

Write $H=Y\times_G Z$ with projections $p,q$. The two `OnTori` witnesses
supply maximal tori $T,T'$ of $H$ and maps $r:T\to U$, $s:T'\to V$
to maximal tori of $Y,Z$, respectively. After base change to the algebraic
closure, `Choice.exists_isConjugationComparison` gives a conjugation by
$g\in H$ restricting to $e:T\simeq T'$.

The map of cocharacters
$$
  X_*(T)\longrightarrow X_*(U)\times X_*(V),\qquad
  x\longmapsto (r\circ x,s\circ e\circ x)
$$
is injective. Equality in the second coordinate gives equality after
projection by $q$ and conjugation by $q(g)$. Cancelling this automorphism
and using equality after $p$ gives equality in $H$ by the base-changed
pullback. The inclusion of $T$ is monic, which finishes the argument.

`Langlands.Topology.exists_complex_character_extension` now extends any
complex character of $X_*(T)$ to the product. Restricting to each factor
expresses the original character as the product of the two pullbacks.
Every central point of the dual of $H$ lies in the dual torus of $T$ by
self-centralization. Apply this factorization, both `OnTori` equations and
`DualModel.compare` for $e$. With $i,j$ denoting the two dual maps, the
central point has the form $i(u)w j(v)w^{-1}$ with $u,v,w$ dual elements.

## Removing conjugation

Write $f,g$ for the original lifts. For any target dual element write it as
$t i(f(h))$ with $t$ central and $h$ over the identity. Apply the preceding
factorization to $t$. The same generation hypothesis gives
$w=c i(f(k))$ and $j(v)=d i(f(m))$ with $c,d$ central and $k,m$ over the
identity. Agreement gives $d=j(vg(m)^{-1})$. Centrality then gives
$$
  t i(f(h))=i\bigl(f(h)u f(k)f(m)f(k)^{-1}\bigr)\, j\bigl(vg(m)^{-1}\bigr).
$$
Both arguments are over the identity and the second image is central, as
required.
