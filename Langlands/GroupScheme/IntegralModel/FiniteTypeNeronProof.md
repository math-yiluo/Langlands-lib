# The greatest bounded subgroup criterion on a geometric disc

`Langlands.GroupScheme.IntegralModel.finiteTypeNeronOfBounded` proves
`FiniteTypeNeronOfBoundedStatement` in the same namespace. Let $k$ be an
algebraically closed field, $R=k[[t]]$ and $K=k((t))$. Let $T$ be an affine
$K$-group scheme and let $M$ be a smooth integral model of $T$ with generic
identification $m:M_K\simeq T$. Suppose the image of $M(R)$ is the greatest
algebraically bounded subgroup of $T(K)$ for the $t$-adic valuation.

Then every smooth quasi-compact group scheme $H$ over $R$ with a specified
isomorphism $e:H_K\simeq T$ admits a unique homomorphism $g:H\to M$ over
$R$ with $m\circ g_K=e$. The section map $M(R)\to T(K)$ is injective.
Every other integral model with this finite type Néron property admits a
unique isomorphism to $M$ respecting the generic identifications.

The motivation is Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), §3.8, printed p. 48, first paragraph
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Ngô describes the finite type mapping property and the bounded subgroup
for the regular centralizer. The implication proved here is a derived
criterion for a supplied model. It requires no torus or connectedness
hypothesis. Constructing such a model and identifying its bounded subgroup
are separate problems.

## Boundedness for a quasi-compact source

For a scheme $X$ over $R$, `genericSection` takes a section $x$ to the
point $x_K$ of the pullback $X_K$ using the pair consisting of the
restriction of $x$ and the identity of $\operatorname{Spec} K$.
`genericSection_comp` proves naturality. For a group scheme, `section_eq`
identifies this construction with `baseChangeSectionHom`.

On an affine chart $U=\operatorname{Spec} A$ the equivalence
`ringBaseChangeCoordinateAlgEquiv` identifies $K\otimes_R A$ with the
coordinate ring of $U_K$. Under this equivalence $1\otimes a$ is the
pullback of $a$ by the first projection. The formula `eval_one_tmul`
identifies its evaluation at $x_K$ with the image in $K$ of $x^*(a)$.
The proof uses naturality of the isomorphism between the global sections
of a spectrum and its ring.

Fix a regular function on $T$ and pull it back by $e$ to each generic
chart of $H$. For the resulting function $z$ on $U_K$, `chart_denominator`
uses `IsLocalizedModule.surj` to find $s\ne 0$ in $R$ and $a\in A$ with
$s z=1\otimes a$. Thus $s z(x_K)$ belongs to $R$ for every $x\in U(R)$.
Since power series have valuation at most one in multiplicative notation,
$s^{-1}$ gives a uniform bound on this chart.

`bounded_sections` chooses a finite affine subcover using quasi-compactness
of $H$ over the affine base. Every section factors through a member of the
cover by `factor_section`. Indeed, a chart containing the image of the
closed point contains the entire image, since every point of the local
spectrum specializes to the closed point. `finite_bound` uses totality of
the valuative relation to combine the finitely many nonzero bounds.
This proves boundedness separately for each regular function, without
any topological compactness assertion about $H(R)$.

The image of $H(R)$ in $T(K)$ is the range of the composite of the generic
section homomorphism and the map on points induced by $e$. Greatest
boundedness now puts this subgroup inside the image of $M(R)$. Equivalently,
$f=m^{-1}\circ e$ carries every generic section from $H(R)$ to one from
$M(R)$.

## Extension on affine charts

The power series ring is a Henselian discrete valuation ring. The
constant-coefficient identification `PowerSeries.residueFieldOfPowerSeries`
makes its residue field algebraically closed, hence separably closed.
On any smooth affine chart $U$, `chart_integral` uses
`tensor_mem_range_of_integral_evaluations` from
`IntegralModel.SmoothHomExtensionProof`. This lemma detects membership in
the image of $A\to K\otimes_R A$ by testing every algebra section
$A\to R$. Its proof uses reducedness of the smooth special fibre and
Henselian lifting of residue points to detect divisibility by a uniformizer,
then removes powers of the uniformizer from a denominator. Here
`smooth_affineCoordinateRing` supplies smoothness of $A$. Each algebra
section gives a scheme section through `affineSchemePointEquiv` and
`rationalPointEquiv`. The evaluation formula on $1\otimes a$ identifies
the two $K$-algebra evaluations by the tensor product universal property.

Apply this test to the pullback of each coordinate of $M$ along
$U_K\to H_K\xrightarrow{f}M_K\to M$. Its values are integral by the
section containment just proved. Flatness of $U$ makes the coordinate
restriction injective by `IntegralPointIsoCriterion.includeRight_injective`.
In `affine_factor` the unique coordinate preimages therefore form a ring
homomorphism, whose spectrum gives $U\to M$. In `affine_extension` the
same injectivity shows that this map respects the base. Equality of its
generic fibre with the prescribed map is checked on the two projections
of $M_K$.

## Gluing and the group laws

`scheme_extension` applies the affine construction to the affine cover of
$H$. On each overlap the two maps agree generically. The overlap is flat
over $R$ and the target is separated, so
`Langlands.AbelianScheme.genericFibre_map_injective` gives equality.
`glueMorphisms` produces the global map, and the structure-map identity
holds on the cover. To check its generic fibre, `cover_ext` pulls the
cover back along $H_K\to H$ and factors each resulting chart map through
the corresponding base-changed chart. Thus the constructed map has generic
fibre $f$ even when $H$ is non-affine.

In `group_extension`, the sources of the unit and multiplication identities
are $\operatorname{Spec} R$ and $H\times_R H$, both flat over $R$. The same
generic injectivity therefore reflects these identities via
`Langlands.AbelianScheme.isMonHom_of_map`. The resulting group morphism is
unique by generic injectivity on $H$ after cancellation of $m$.

Finally `integralPointMap_injective` from `IntegralModel.HenselianReduction`
gives injectivity on sections. For a second model $N$ with the mapping
property, `compatible_iso` applies the two mapping properties in opposite
directions. Both models are quasi-compact by affineness. The composites
restrict to identities, hence are identities by `hom_eq_of_generic`. The
uniqueness of the map from $N$ to $M$ determines the isomorphism.
