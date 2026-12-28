# The adelic complex at a finite index

The namespace `Langlands.Endoscopy.Rigid.Global.AdelicLevel` implements
$H^2(\mathbb A,T_i\to U_i)$ of T. Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations* (2018),
`kaletha-global-rigid-inner-forms-2018`, §3.5 pp. 39–40, between (3.17)
and Proposition 3.5.2 (PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`).
The coefficient groups are `Resolution.AdelicT` and `Resolution.AdelicU`,
with the discrete topologies and the actions described in
[AdelicResolution](AdelicResolution.md). Write $f_i:T_i\to U_i$ for the
isogeny and $\Gamma=\operatorname{Gal}(\bar F/F)$.

`Cocycle` consists of continuous cochains $(a,b)$ of degrees $(2,1)$
with $da=1$ and $f_i(a)=db$. `Change` from $(a,b)$ to $(a',b')$ consists
of cochains $(t,u)$ of degrees $(1,0)$ with
$$
 a(\sigma,\tau)t(\sigma\tau)=t(\sigma)\,{}^\sigma t(\tau)a'(\sigma,\tau),
 \qquad b(\sigma)\,{}^\sigma u=f_i(t(\sigma))u b'(\sigma).
$$
The relation is existence of such a pair: identity, inverse and
composition use the constant identity, pointwise inverse and pointwise
product. `H2` is the quotient by this relation. There is no surjectivity
assumption on $f_i$ with geometric adelic coefficients. Transitions
on cocycles and changes apply `downT` and `downU`; equivariance and the
commuting isogeny square preserve the identities.

`AdelicComplex.H2.atStage` projects the quotient of the inverse-limit
complex to this quotient at one stage. It descends because a compatible
change of representatives gives a change at that stage. A band-valued
cocycle maps into the first torus with trivial second component
(`ofBand` and `ofGlobal`). The point embedding lies in the isogeny
kernel. In `LevelH2.adelicImage` a global band comparison cochain maps
into the first torus with degree-zero component $1$, so this operation
is independent of the representative. `BandH2.adelicImage_atStage`
identifies the stage projection of a continuous global image with the
finite-level image of the corresponding finite class; the two maps
use the same point homomorphism on representatives.

This construction does not identify equality in the inverse-limit
quotient with equality at all stages, and it does not compute the
finite adelic groups as restricted products of local groups.
