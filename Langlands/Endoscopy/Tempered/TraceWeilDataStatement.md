# Auxiliary Weil data from a trace-preserving toral map

`Langlands.Endoscopy.Tempered.TraceWeilDataStatement` gives a way to use the
classical calculation in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5 (pp. 189–195), in the numerical identities used in D.3 and D.4.
The auxiliary quadratic forms here are restrictions of half-diagonal trace
forms. The canonical root forms defined by brackets in D.3 can differ from
these restrictions.

Fix a `PadicField`, its topological data, an additive character $\psi$ and
one self-dual measure $\mu$. Take classical matrix trace pairings
$\beta,\beta_1,\beta_2$ with coefficient lists $C,C_1,C_2$ satisfying
`CartanLines.Endoscopic`. Let $\beta'$ be linearly isometric to the sum of
$\beta_1$ and $\beta_2$. The four spaces are finite-dimensional with their
module topologies. Assume the following data.

* A linear decomposition $z:S\oplus U\oplus W\to V'$ by an isomorphism of
  finite-dimensional spaces. The $U$ summand pairs trivially with $S\oplus U$
  and the $W$ summand pairs trivially with $S\oplus W$ under $\beta'$.
* A linear map $\iota:S\to V$ pulling $\beta$ back to the restriction of
  $\beta'$ along $s\mapsto z(s,0,0)$.
* A nonzero splitting factor $\Delta_{\rm spl}$ and a Whittaker factor
  $\Delta_w$ related by
  $$
  \Delta_w=\frac{E(C)}{E(C_1)E(C_2)}\Delta_{\rm spl},
  $$
  where $E$ denotes `CartanLines.tateProduct` for $\psi,\mu$.

Then there exists `D : WeilData ψ β β'` satisfying `D.Kottwitz` with
these Whittaker and splitting factors and with the opposite factor equal
to the splitting factor. Its minimal torus epsilon values at $\psi$ are
$E(C)$ and $E(C_1)E(C_2)$, and its common torus epsilon function equals
the endoscopic one. The two changes of quadratic form are identities,
and the endoscopic complement has complementary isotropic subspaces.
The two decompositions send $\iota(t)$ and $z(t,0,0)$ to the same toral
coordinate with both complementary coordinates zero.

The statement concerns the numerical data used for scalar removal. It assumes
the linear toral comparison and the Whittaker factor relation. It makes no
assertion that the map comes from an admissible isomorphism of tori or that
the auxiliary forms coincide with the canonical bracket forms.
