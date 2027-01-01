# Placing the comparison point in a prescribed apartment

Suppose `Chart.KPPoint` identifies the rational chart lattices at a position
with the lattices of a building point $y$. Let $h$ transport the building
datum's maximal split torus to a maximal split torus contained geometrically
in the chart torus. `KPPoint.apartment_placement` gives $x$ in the datum's
apartment such that $y=h x$. It assumes adjoint compatibility, separation
of building points by rational-depth lattices, and invertibility of $2$ in
the valuation ring.

Choose a generic cocharacter of the datum's split torus. Present $h^{-1}y$
as a translate of an apartment point and take a chamber whose closure
contains that point. Iwasawa decomposition with respect to this chamber
writes the translating element as a unipotent factor, a normalizer factor
and a parahoric factor. The last fixes the point and the normalizer acts on
the apartment. Thus $y=h g x$ with $g$ in the cocharacter's unipotent
radical.

For rational depth $d$, denote the lattice at $x$ by $V_d$. Equivariance
makes the lattice comparison independent of the presentation of $y$.
For a homogeneous $X\in V_d$ at nonnegative depth, the chart bound holds
for $\operatorname{Ad}(hg)X$. The cocharacter transported by $h$ lies in
the chart apartment by `inApartment_restrict`. The projection argument of
`FacetSplitBoundWeight` therefore gives the bound for
$\operatorname{Ad}(h)X$. Translating this bound back using the presentation
$h g x$ puts $\operatorname{Ad}(g^{-1})X$ in $V_d$. By
`lieFiltration_le_of_weight_vectors` this holds on the whole lattice.
For arbitrary rational depth, `mem_lieFiltrationReal` reduces membership to
that of scalar multiples at the nonnegative depth $d+\lceil-d\rceil_+$.
The adjoint action commutes with these scalars.

Write $A=\operatorname{Ad}(g)$ and $N=A^{-1}-1$. The proof promotes
$A^{-1}V_d\subseteq V_d$ to $AV_d=V_d$ using nilpotence of $N$. For
$X\in V_d$ it proves $AX\in V_d$ by induction on an exponent killing $X$
under $N$. The inductive step applies the hypothesis to $NX\in V_d$ and
uses $AX=X-A(NX)$. The opposite inclusion follows from inverse stability.
Thus all rational-depth lattices at $g x$ and $x$ coincide, and point
separation gives $g x=x$.
