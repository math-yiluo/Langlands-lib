# Proof of the linear component projection

`Langlands.Ngo.LinearSpringer.branchComponents` proves
`BranchComponentsStatement`, the geometric component calculation of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.6.2, p. 46.

Let $k$ be algebraically closed, $R=k[[t]]$ and $K=k((t))$. Let
$P\in R[X]$ be monic of positive degree and separable over $K$. Write
$B=R[X]/(P)$, $E=K[X]/(P)$ and $D$ for the integral closure of $R$
in $E$. Choose any finite bases of $B$ and $D$ over $R$. Let $J,H$ be
the corresponding unit group schemes and $F,G$ their functors of
framed disc torsors. We show that the projection
\[
 F(k)\simeq E^\times/B^\times \longrightarrow E^\times/D^\times\simeq G(k)
\]
has the connected components of $F(k)$ as its fibres. For this topological
assertion take any ind-scheme presentations of $F,G$ with the stages of
$G$ of finite type, and use the final topology on rational points of the
stages. The construction of the projection itself needs no presentations.

## The projection on framed classes

`Loop.mapGroupOfTwists` constructs extension of structure group for the map
$J\to H$ using `FppfTorsor.twistedTorsorStatement`. Its effect on the
framed trivial torsors over every coefficient algebra is given by
`Loop.extendClass_ofLoop`.
`Loop.fieldCosetComparison` gives representatives by loops over $k$.
`algebraPointsEquiv` identifies these loops with the units of the generic
algebra. For positive loops the tensor product over $R$ simplifies by the
left unit isomorphism. Compatibility with restriction to the puncture then
identifies the integral subgroups with $B^\times,D^\times$ respectively.
Thus the framed classes are the two quotients of $E^\times$.

The isomorphism $e:K\otimes_R B\to E$ from `spectralOrder` takes
$1\otimes b$ to the image of $b$ under `orderMap`. The corresponding map
$K\otimes_R D\to E$ sends $a\otimes d$ to $ad$. Its composite
with the bijection `laurent_map_orderToNormalization_bijective` agrees
with $e$ on pure tensors, hence everywhere, so it too is an isomorphism.
By `algebraPointsEquiv_map` the resulting generic unit is unchanged on
pushing a loop from $J$ to $H$. Thus **every** natural transformation
compatible with the change of group on loops sends the class of $x$ modulo
$B^\times$ to the class of $x$ modulo $D^\times$ on $k$-points.

## Connectedness of the fibres

For $u\in D^\times$ use the tensor unit isomorphism to view it as a
positive loop of $H$. In `interpolate`, extend its coefficients to
$k[z]$ and form $w=1+z(u-1)$ in $k[z][[t]]\otimes_R D$.
Let $h\in k[z]$ be the constant coefficient in $t$ of the determinant of
multiplication by $w$. By `FiniteFreeAlgebraUnits.norm_map`, for every
coefficient specialization, $w$ becomes a unit exactly when $h$ does.
Indeed invertibility is detected by the determinant on a finite free
module and then by the constant coefficient of a power series. At $0,1$
the specializations are $1,u$, so both are points of the principal open
$\operatorname{Spec} k[z,1/h]$. This gives a positive loop of $H$ over a
finite type integral algebra, with the prescribed specializations.

Given two loops of $J$ with the same normalized class, their images in the
loops of $H$ differ on the right by such a positive loop. Multiply the first
image by the interpolating family and lift back using `Loop.bijective_loops`
and `isIso_baseChange_unitsMap`. Injectivity on loops gives the prescribed
endpoints. Mapping the resulting loops to framed classes respects these
specializations by `Loop.ofLoop_map_rel`.

For an ind-scheme presentation, a family over a finite type integral algebra
factors through a single stage by exhaustiveness. Each open subset of the
geometric point space pulls back on rational points to an open in the
spectrum, by `geometricTopology_spec` and naturality of the stage map.
Two such opens meeting the image of the family have intersecting inverse
images by irreducibility. The intersection contains a closed point by the
Jacobson property and this point is rational since $k$ is algebraically
closed. Hence the image of the rational points is preirreducible and both
endpoints belong to one connected component.

## Separating the components

By `branchGrassmannian`, $G(k)\to G(L)$ is surjective for every
algebraically closed extension $L/k$. Applying `constantOnDomains_of_fields`
to the presentation of $G$ makes every family over a domain constant.
Since the stages of $G$ are of finite type, `ConstantOnDomains.finite_stagePoints`
gives finiteness of each stage's rational points. Hence $G(k)$ is discrete
by `geometricTopology_spec`. The projection is continuous by
`geometricContinuity`, so each component lies in a single fibre. The preceding
interpolation gives the converse. Finally the projection is surjective by
the generic isomorphism and the field comparison. The two surjections to
components and to normalized classes therefore have the same fibres,
giving the bijection
\[
 \pi_0(F(k)) \simeq E^\times/D^\times,\qquad
 \operatorname{component}([x]_B)\longmapsto [x]_D.
\]
In particular the component containing $[1]_B$ consists of the image of
$D^\times$ in $E^\times/B^\times$.
