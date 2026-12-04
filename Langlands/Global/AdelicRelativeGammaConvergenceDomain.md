# A common negative coroot domain for the cone profiles

The module `Langlands.Global.AdelicRelativeGammaConvergenceDomain` shows that the
convergence condition of the relative split cone profiles holds on a region
\(\operatorname{Re}\omega(\alpha^\vee)<-B\) for all simple roots \(\alpha\), with one
constant \(B\) for all label pairs.

Let \(G\) be connected reductive over \(F\) with a maximal split torus \(T\), a generic
cocharacter \(\nu\) and relative root reflection data \(D\), and let
\(\mathfrak a_0 = X_*(T)\otimes\mathbb R\) (`V T`). Let \(R\subseteq P\) be sets of
simple roots. For \(\alpha\in P\setminus R\), the all-root cone direction is
`splitCoordinateVector R P` applied to the image of the basis vector of \(\alpha\) under
the all-root cone equivalence `coneEquiv (mixed_bijective …) univ`. Its negative \(H_\alpha\)
is the normalized chamber edge of `allRootCone_normalizedEdge`: \(\beta(H_\alpha)=0\) for
\(\beta\in R\), its projection to \(\mathfrak a_P\) vanishes, and
\(\beta(H_\alpha)=\delta_{\alpha\beta}\) for \(\beta\in P\setminus R\). Thus \(H_\alpha\) is
the fundamental coweight of \(\alpha\) in \(\mathfrak a_R^P\). For complex character
parameters \(\lambda,\lambda'\) of \(P_R\), `relativeGammaPairExponent` is
\(e_{\lambda,\lambda'}=\langle\lambda+\overline{\lambda'}-2\rho_{P_R},\,\cdot\,\rangle\)
composed with the projection of \(\mathfrak a_0\) to the character dual of \(P_R\). For
families \(\lambda_j\), \(\lambda'_{j'}\), `RelativeGammaShellConvergence` holds at
\(\omega\) when \(\operatorname{Re}(e_{\lambda_j,\lambda'_{j'}}+\omega)(-H_\alpha)>0\) for
all \(j\), \(j'\) and \(\alpha\in P\setminus R\).

## Statements

`allRootCone_edge_weight_nonnegative`. Let \(R\subseteq P\) with \(P\) simple and
\(\alpha\in P\setminus R\). Write \(\varpi^P_\beta\) for the relative weights `weight`
of \(P\). Then \(\varpi^P_\beta(H_\alpha)\ge 0\) for all \(\beta\in P\), the sum
\(\sum_{\beta\in P}\varpi^P_\beta(H_\alpha)\) is positive, and
\(H_\alpha=\sum_{\beta\in P}\varpi^P_\beta(H_\alpha)\,\beta^\vee\).

`exists_negativeCorootParameters_relativeGammaShellConvergence`. Let \(R\subseteq P\)
with \(P\) simple, and let \(\lambda_j\) (\(j<k\)) and \(\lambda'_{j'}\) (\(j'<k'\)) be
complex character parameters of \(P_R\). Then there is \(B\ge 0\) such that
`RelativeGammaShellConvergence` holds for every \(\omega\) in
`negativeCorootParameters ν D B`, that is, every \(\omega\) with
\(\operatorname{Re}\omega(\alpha^\vee)<-B\) for all simple roots \(\alpha\).

## Proof

An element of the coroot span of \(P\) is the combination of the coroots
\(\beta^\vee\), \(\beta\in P\), with coefficients its weights \(\varpi^P_\beta\)
(`weight_coroot`, by induction over the span). The edge \(H_\alpha\) lies in that span.
Every root of \(P\) is nonnegative on it, and each weight is a nonnegative combination
of simple roots with coefficient at least \(\tfrac12\) at its own root
(`exists_weight_eq_sum_eval`). So all weights are nonnegative on \(H_\alpha\), and the
weight of \(\alpha\) is at least \(\tfrac12\).

For the second statement let \(c_\alpha=\sum_\beta\varpi^P_\beta(H_\alpha)>0\) and
\(r_{j,j',\alpha}=\operatorname{Re}e_{\lambda_j,\lambda'_{j'}}(H_\alpha)\). Take
\(B=\sum\max(r/c_\alpha+1,0)\) over all \((j,j',\alpha)\). If
\(\operatorname{Re}\omega(\beta^\vee)<-B\) for every simple \(\beta\), the coroot
expansion gives \(\operatorname{Re}\omega(H_\alpha)\le -Bc_\alpha<-r_{j,j',\alpha}\), so
\(\operatorname{Re}(e+\omega)(H_\alpha)<0\), which is the convergence condition.

## Provenance

Lapid's twisted integral \(I(\varphi,\psi,T,\omega)\) converges when
\(\operatorname{Re}(\omega+\mathcal E_P(\varphi)+\mathcal E_P(\psi))\) lies in the
negative chamber \(\mathfrak a^*_{P,-}\) for every \(P\) [E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13
(2011), §5.2, p. 320](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=329).
The module gives one region of this kind, a translate of the negative coroot chamber,
for the exponents of the cone profiles. The positivity of fundamental weights on
chamber edges is standard root-system combinatorics.
