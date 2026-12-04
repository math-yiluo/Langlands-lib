# Root-group power lifts and the rank-one Gauss decomposition on the cover

Let \(F\) be a field, \(n\) a natural number, \(\sigma\) a central cocycle on
\(\mathrm{GL}_{s+1}(F)\) with values in \(\mu_n(F)\), \(\widetilde G\) its
extension and \(q:\widetilde G\to\mathrm{GL}_{s+1}(F)\) the projection. For
\(i\ne j\) and \(a\in F\), the power lift
`kpTransvectionPowerLift σ hij a` (module
`Langlands.Covering.KazhdanPatterson.KPRankOneIdentityResidueStatement`) is
\[
\tilde u_{ij}(a)=\mathbf s\bigl(e_{ij}(a/n)\bigr)^n,
\]
the \(n\)-th power of the cocycle section at the elementary transvection
with parameter \(a/n\). For a simple reflection \(s_i\) (the transposition of
\(i\) and \(i+1\), written `simpleSwap i`) and a lift \(g\) of its
permutation matrix, the same module defines
\[
\gamma_t=g^{-1}\,\tilde u(t)\,\tilde u^-(-t^{-1})\,\tilde u(t)
\qquad(t\in F^\times),
\]
`kpSimpleResidueChangeLift σ g i t`, where \(\tilde u=\tilde u_{i,i+1}\) and
\(\tilde u^-=\tilde u_{i+1,i}\); it lies over the diagonal matrix with
entries \(-t^{-1},t\) at \(i,i+1\). This module proves the identities for
\(\tilde u\), \(\tilde u^-\) and \(\gamma_t\) used to evaluate the
standard intertwining integral of a simple reflection. They are the
computations of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §I.2, pp. 64–65): the rank-one decomposition
\(s^{-1}n=n'\,h_\alpha(x)\eta_0\,n^-\) and the elements
\(h_\alpha(x)\eta_0\) of p. 65, which are the \(\gamma_x\) here.

The main tool is the Library lemma `pow_eq_of_map_eq_of_central_kernel`:
when the kernel of \(q\) is central and killed by \(n\), the \(n\)-th power
of an element of \(\widetilde G\) depends only on its projection. Hence an
identity between power lifts follows from the matching identity between
matrices with parameters divided by \(n\).

## Matrices

For transvections \(e_{ij}(a)\) in \(\mathrm{GL}_r(F)\):
`transvectionUnit_mul_transvectionUnit` (\(e_{ij}(a)e_{ij}(b)=e_{ij}(a+b)\)),
`inv_transvectionUnit`, `transvectionUnit_pow`
(\(e_{ij}(a)^k=e_{ij}(ka)\)), `transvectionUnit_mem_upperUnipotent` from `KPRankOneCell`
(upper unipotent when \(i<j\)),
`diagonalUnits_conj_transvectionUnit`
(\(\operatorname{diag}(t)\,e_{ij}(a)\operatorname{diag}(t)^{-1}=e_{ij}(t_iat_j^{-1})\))
and `permutation_conj_transvectionUnit`
(\(w\,e_{ij}(a)\,w^{-1}=e_{w(i)w(j)}(a)\) for permutation matrices). All
are entrywise computations.

## Conjugating power lifts

`conj_kpTransvectionPowerLift`: if \(q(x)\,e_{ij}(a/n)\,q(x)^{-1}=e_{kl}(b/n)\)
then \(x\,\tilde u_{ij}(a)\,x^{-1}=\tilde u_{kl}(b)\). Indeed
\(x\,\mathbf s(e_{ij}(a/n))^nx^{-1}=(x\,\mathbf s(e_{ij}(a/n))\,x^{-1})^n\),
and \(x\,\mathbf s(e_{ij}(a/n))\,x^{-1}\) and \(\mathbf s(e_{kl}(b/n))\) have
the same projection, so their \(n\)-th powers agree. In the same way:

- `inv_kpTransvectionPowerLift`: \(\tilde u_{ij}(a)^{-1}=\tilde u_{ij}(-a)\);
- `conj_kpTransvectionPowerLift_of_diagonal`: if \(q(x)=\operatorname{diag}(t)\)
  then \(x\,\tilde u_{ij}(a)\,x^{-1}=\tilde u_{ij}(t_iat_j^{-1})\);
- `conj_kpTransvectionPowerLift_of_permutation`: if \(q(x)\) is the
  permutation matrix of \(w\) then \(x\,\tilde u_{ij}(a)\,x^{-1}=\tilde u_{w(i)w(j)}(a)\);
- `kpTransvectionPowerLift_eq_kpUpperUnipotentLift`: for \(i<j\) and
  \(n\ne0\) in \(F\), \(\tilde u_{ij}(a)\) is the canonical lift
  `kpUpperUnipotentLift` of \(e_{ij}(a)\) (module
  `Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation`). The
  canonical lift is a homomorphism on the upper unipotent group, so it
  sends \(e_{ij}(a)=e_{ij}(a/n)^n\) to the \(n\)-th power of the canonical
  lift of \(e_{ij}(a/n)\), which has the projection of
  \(\mathbf s(e_{ij}(a/n))\).

## The simple reflection

Let \(a=i\) and \(b=i+1\) (`i.castSucc`, `i.succ`), and let \(g\) lift the
permutation matrix of \(s_i\).

- `inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap`:
  \(g^{-1}\tilde u_{ab}(t)\,g=\tilde u_{ba}(t)\), by the permutation rule
  applied to \(g^{-1}\), which also lies over the transposition.
- `isInversionRoot_simpleSwap_iff`: the only pair \(p<q\) with
  \(s_i^{-1}(p)>s_i^{-1}(q)\) is \((a,b)\); `simpleInversionRoot` is this
  root and `InversionRoot (simpleSwap i)` has a `Unique` instance.
- `inv_mul_kpTransvectionPowerLift_eq`, the Gauss decomposition on the
  cover:
  \[
  g^{-1}\,\tilde u(t)=\tilde u(t^{-1})\,\gamma_t\,\tilde u^-(t^{-1}).
  \]
  From the definition of \(\gamma_t\) and the inverse rule,
  \(g^{-1}\tilde u(t)=\gamma_t\,\tilde u(-t)\,\tilde u^-(t^{-1})\). Since
  \(q(\gamma_t)\) is diagonal with entries \(-t^{-1},t\) at \(a,b\)
  (`projection_kpSimpleResidueChangeLift`), the diagonal rule gives
  \(\gamma_t\,\tilde u(-t)\,\gamma_t^{-1}=\tilde u((-t^{-1})(-t)t^{-1})=\tilde u(t^{-1})\).

## Scaling

Assume moreover that \(\sigma\) restricted to the diagonal torus is the
pairing `torusPairing H c` of a bimultiplicative \(H\), so that the
central power section `kpTorusPowerSection` (module
`Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl`) is defined: it lifts
\(\operatorname{diag}(t)^n\) into the centre of the covered torus.

`kpSimpleResidueChangeLift_pow_mul`: for \(y,t\in F^\times\),
\[
\gamma_{y^nt}=P\bigl(\alpha^\vee_{ba}(y)\bigr)\,\gamma_t,
\]
where \(P\) is `kpTorusPowerSection` and \(\alpha^\vee_{ba}(y)\) is the
diagonal element `kpRootDiagonal b a y` (entry \(y\) at \(b\), \(y^{-1}\) at
\(a\)). Proof: let \(e=P(\mathbf 1_a(y))\), which lies over the diagonal
matrix with \(y^n\) at \(a\) and \(1\) elsewhere. The diagonal rule gives
\(e\,\tilde u(t)\,e^{-1}=\tilde u(y^nt)\) and
\(e\,\tilde u^-(-t^{-1})\,e^{-1}=\tilde u^-(-(y^nt)^{-1})\). The Weyl rule
`kpTorusPowerSection_weyl` and `kpDiagonalWeylPullback_swap_mulSingle`
give \(g^{-1}eg=P(\mathbf 1_b(y))\). Since \(e\) is central in the
covered torus, it commutes with \(\gamma_t\), so
\[
\gamma_{y^nt}=g^{-1}e\,(\tilde u(t)\tilde u^-(-t^{-1})\tilde u(t))\,e^{-1}
=(g^{-1}eg)\,e^{-1}\gamma_t=P(\mathbf 1_b(y))P(\mathbf 1_a(y))^{-1}\gamma_t .
\]

## Local field facts

Now let \(F\) be a nonarchimedean local field with \(n\ne0\) in \(F\) and
\(D\) a local splitting.

- `kpInversionLift_simpleSwap`: the canonical lift `kpInversionLift`
  (module `Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates`)
  with inversion coordinate \(X\) is \(\tilde u_{ab}(X(a,b))\); both are the
  canonical lift of the same transvection.
- `kpTransvectionPowerLift_mem_kpWhittakerSubgroup`: for \(i<j\),
  \(\tilde u_{ij}(a)\) lies in the lifted upper unipotent group.
- `continuous_kpTransvectionPowerLift_simple`: \(t\mapsto\tilde u_{ab}(t)\)
  is continuous for the topology of \(D\), by the previous identification
  and `continuous_kpInversionLift`.
- `kpRootDiagonal_comp_simpleSwap`, `upperRootProduct_one_kpRootDiagonal`
  and `kpTorusModulus_of_kpRootDiagonal`: the modulus of the lifted upper
  unipotent group at any lift of \(\alpha^\vee_{ab}(y)\) is
  \(|y|_F^2\). The root product over all positive roots factors as the
  product over the roots inverted by \(s_i\) times the product over the
  others (`upperRootProduct_one_eq_mul`). The second factor is \(1\): it is
  multiplicative and takes the same value at \(t\) and at
  \(t\circ s_i=t^{-1}\) (`upperRootProduct_one_mul_comp`), so its square is
  \(1\). The first is \(|t_a|/|t_b|=|y|^2\). The module then applies
  `kpTorusModulus_eq` (module
  `Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter`).
