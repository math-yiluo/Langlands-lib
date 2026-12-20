# Restriction to an index-two subgroup and the outer average

`Langlands.Endoscopy.Tempered.cliffordRestriction` proves both identities in
[`CliffordRestrictionStatement`](CliffordRestrictionStatement.md). Write
$G=H\sqcup\epsilon H$ with $\epsilon^2=1$ and $h\epsilon=\epsilon c(h)$.
For an admissible representation $\sigma$ of $H$ and an endomorphism $S$ of
its space, write $\Theta_{\sigma,S}(f)=\operatorname{tr}(\sigma(f)S)$ and
$\Theta_\sigma=\Theta_{\sigma,1}$. Every integrated action here uses the
specified Haar measure $\nu$ on $H$. For a Schwartz–Bruhat function $f$ on
$H$, `outerAverage` is

$$f^+=\tfrac12(f+f\circ c^{-1}).$$

## The operator on two conjugate summands

Let $j:\sigma\to\rho|_H$ be an $H$-intertwiner with $\rho|_H$ admissible.
The hypothesis `ConjugatePieces` says that the following map is bijective.

$$J(x,y)=jx+\rho(\epsilon)jy.$$

Under $J$, the action of $h\in H$ has diagonal blocks $\sigma(h)$ and
$\sigma(c(h))$. Thus $q=\operatorname{pr}_2 J^{-1}$ gives a short exact
sequence of $H$-representations

$$0\longrightarrow\sigma\xrightarrow{j}\rho|_H\xrightarrow{q}
  \sigma\circ c\longrightarrow 0.$$

If $Tj=jS$ and $T$ commutes with $\rho(\epsilon)$, then
$TJ(x,y)=J(Sx,Sy)$, so $qT=Sq$. In `Restriction.pieces_trace`,
`BaseChange.twistedDistribution_shortExact` adds the traces on the
subrepresentation and quotient. Since $c$ preserves $\nu$,
`Character.integratedAction_comp_automorphism` identifies the integrated
action of the quotient on $f$ with that of $\sigma$ on $f\circ c^{-1}$.
Applying the equality to $Sx$ and taking finite-rank traces gives

$$\Theta_{\rho|_H,T}(f)=\Theta_{\sigma,S}(f)+
  \Theta_{\sigma,S}(f\circ c^{-1})=2\Theta_{\sigma,S}(f^+).$$

This argument allows reducible summands.

## Counting the restriction fibre

`Restriction.fibre` takes an irreducible $\sigma$ and a finite nonempty
family of pairwise inequivalent irreducible $G$-representations $\pi_a$
with admissible restrictions. Each restriction admits a nonzero map from
$\sigma$, and the family is closed under the sign twist. The claim is

$$\sum_a\Theta_{\pi_a|_H}(f)=2\Theta_\sigma(f^+).$$

Choose $\rho=\pi_a$ and a nonzero $j$ as above. Irreducibility of $\sigma$
makes $j$ injective. The image of $J$ is nonzero and stable under $H$ and
under $\epsilon$, which swaps the two coordinates. These generate $G$, so
irreducibility of $\rho$ makes $J$ surjective.

**If $j$ is onto, there are two labels.** Now $j$ identifies $\sigma$ with
$\rho|_H$. Sign closure supplies an $H$-equivalence $e$ to $\pi_b|_H$ with
$e\rho(\epsilon)=-\pi_b(\epsilon)e$. The labels are distinct, since
`admissibleSchur_scalarEndomorphism` would make a self-equivalence scalar,
which contradicts anticommutation with an invertible operator over $\mathbb C$.
For any other member $\tau$ inequivalent to $\rho$, let $k$ be its nonzero
map from $\sigma$ and put $A=kj^{-1}$. The map

$$A+\tau(\epsilon)A\rho(\epsilon)$$

intertwines both $H$ and $\epsilon$, so it vanishes by irreducibility and
inequivalence. Consequently $A$ anticommutes with the two actions of
$\epsilon$, and $Ae^{-1}$ is a nonzero $G$-intertwiner from $\pi_b$ to
$\tau$. This forces the label of $\tau$ to be $b$. The two restricted
characters agree by $e$. The maps $j$ and $\rho(\epsilon)j$ identify
$\sigma$ and $\sigma\circ c$, respectively, with $\rho|_H$. Transport of
the integrated action therefore makes each contribution $\Theta_\sigma(f^+)$.

**If $j$ is not onto, there is one label.** The vectors $x$ with
$jx\in\rho(\epsilon)\operatorname{im}j$ form a subrepresentation of
$\sigma$. If it were the whole space, applying $\rho(\epsilon)$ to the
inclusion would give the reverse inclusion. The two images would coincide,
forcing $j$ onto since $J$ is onto. Thus the subrepresentation is zero,
and injectivity of $j$ gives injectivity of $J$. For any member $\tau$
with nonzero map $k$, put $K(x,y)=kx+\tau(\epsilon)ky$. The diagonal and
swap formulas make $KJ^{-1}$ a nonzero $G$-intertwiner. Hence $\tau$ has
label $a$. Applying `Restriction.pieces_trace` with identity operators to
this single term gives the required sum.

## Relation to the orthogonal group

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
Remark 1.6.2 (1) and (3), pp. 22–23, uses the determinant twist and the
average over the outer involution. Here $c^{-1}=c$ because $\epsilon^2=1$.
The fibre formula explains how the factor $[G:H]^{-1}$ in that comparison
cancels the two contributions. Remark D.2.2, p. 182, uses connected tests
and the same index normalization for the intertwining trace. The first
formula gives the calculation when the decomposition and compatible
operators are supplied.
