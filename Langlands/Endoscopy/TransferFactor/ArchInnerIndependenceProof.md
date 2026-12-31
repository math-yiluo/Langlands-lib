# Independence of the inner-form relative factor at infinity

`Arch.Weil.innerFormRelativeFactorIndependence` proves
[`InnerFormRelativeFactorIndependenceStatement`](ArchInnerFormStatements.md).
With the transfer data and twist fixed, two witnessed values at the same
strongly regular pairs agree, even with different twisting cochains and
different presentations of the quotient torus. This is the comparison of
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§3.4 and Theorem 3.7.A. The proof adapts the admissible embedding and
lattice arguments of [AdmissibleEmbeddingTransport](AdmissibleEmbeddingTransport.md)
and [WeilInnerDual](WeilInnerDual.md).

The lemma `independence` applies the [transport and cancellation calculation](ArchInnerTransport.md)
with `dual_pullback`. The latter proves that the map $m\colon U\to V$ induced
by the two changes of torus pulls the new character $s_V$ back to $s_U$.
The test `eq_of_isInvariantQuotient_of_saturation` has two parts, agreement
on the right preimage torus and triviality on a saturated subgroup of
$X_*(U_K)$.

## Pinned coordinates

`compare_admissible` identifies the two images of each endoscopic torus
compatibly with the conjugations on the simply connected preimages.
The argument transports coroots and uses the centralizer bounds at the
regular points. The pinned lattice map $\ell$ is surjective by the
centralizer condition on the dual torus. For a pinned coordinate $y$ whose
pairings with the endoscopic roots are divisible by $n$, `transport_coordinate`
expresses the new coordinate as $y+nd$ with $d$ in the endoscopic coroot
span. By `pinned_trivial` its correction has trivial character. Taking
$n=1$ and comparing the two identifications with the fixed dual element
proves agreement on the right preimage torus.

## Saturation

Write $l,r$ for the two maps to $U$, and $\varphi$ for the identification
of the preimage lattices in `IsSUElement`. For
$$
 n\lambda=r_*\varphi(\nu)-l_*\nu
$$
we may take $n>0$ by changing signs. Evaluation at every $n$th root of
unity puts the two lifts at the same central point of the cover, by the
kernel condition on $U$. The [cover and torus factorization](ArchChoicePoint.md)
realizes the identification on cocharacters by conjugation and proves that
such a central point has central image. Root divisibility then passes to
the pinned coordinates by `dvd_of_central`.

Let $f,g$ denote the two transports and $\varphi_b$ the new identification.
By `divisible_lift`, $g_*\varphi(\nu)-\varphi_b(f_*\nu)=n\delta$.
The two pinned coordinates are $y+nd$ and $y+nd'$. Thus `divided_coordinate`
identifies the projected correction with the image of $d'-d$, which the
character kills. Subtracting the right image of $\delta$ from $m_*\lambda$
gives the saturation relation in $V$. Triviality there proves the required
triviality on $\lambda$, completing the pullback and hence the comparison.
