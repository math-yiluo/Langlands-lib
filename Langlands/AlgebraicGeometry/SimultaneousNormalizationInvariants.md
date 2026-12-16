# Local constancy of the invariants of a simultaneous normalization

Let \(y:Y\to S\) be a projective flat morphism of schemes whose fibres are
reduced of dimension one (`IsReducedCurveFamily y`), and \(\xi:Z\to Y\) a
simultaneous normalization of it in the sense of Definition 5.1.1 of B. C.
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), printed p. 91 (`IsSimultaneousNormalization y ξ`, both from
`Langlands.AlgebraicGeometry.SimultaneousNormalization`). This file defines
the module \(\xi_*\mathcal O_Z/\mathcal O_Y\) and states the two parts of
Ngô's Proposition 5.1.2 (printed p. 91; source
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). It
states them and does not prove them.

## Definitions

- `structureToPushforward ξ`: the morphism of \(\mathcal O_Y\)-modules
  \(\mathcal O_Y\to\xi_*\mathcal O_Z\) given by \(\xi\).
- `normalizationQuotient ξ`: its cokernel \(\xi_*\mathcal O_Z/\mathcal O_Y\),
  taken in the abelian category of \(\mathcal O_Y\)-modules, and
  `normalizationQuotientπ ξ` the projection
  \(\xi_*\mathcal O_Z\to\xi_*\mathcal O_Z/\mathcal O_Y\).
- `fst_comp_eq_normalizationBaseChange_comp_fst`: for \(t:T\to S\), the square
  formed by \(\xi\), its base change
  \(\xi_T:Z_T=Z\times_S T\to Y_T=Y\times_S T\) (`normalizationBaseChange y ξ t`)
  and the first projections \(t'':Z_T\to Z\), \(t':Y_T\to Y\) commutes.
- `structurePushforwardBaseChange y ξ t`: the base change morphism
  \(t'^*\xi_*\mathcal O_Z\to\xi_{T*}\mathcal O_{Z_T}\) of that square, the
  morphism `Modules.DerivedSections.pushforwardBaseChangeOf` applied to the
  structure morphism \(\mathcal O_Z\to t''_*\mathcal O_{Z_T}\).

## Statements

`NormalizationQuotientDirectImageStatement` is Ngô 5.1.2 (1) together with
the compatibility of its module with base change. With
\(Q=\xi_*\mathcal O_Z/\mathcal O_Y\), it asserts:

- the direct image \(y_*Q\) is a locally free \(\mathcal O_S\)-module of
  finite type (`SheafOfModules.IsLocallyFree` and
  `SheafOfModules.IsFiniteType`);
- for every morphism \(t:T\to S\), with \(y_T:Y_T=Y\times_S T\to T\) and
  \(t':Y_T\to Y\) the two projections, the base change morphism
  \(t^*y_*Q\to y_{T*}t'^*Q\) (the morphism
  `Modules.DerivedSections.pushforwardBaseChange` of the cartesian square) is
  an isomorphism;
- there is an isomorphism \(e:t'^*Q\cong\xi_{T*}\mathcal O_{Z_T}/\mathcal O_{Y_T}\)
  with the quotient of the base changed morphism \(\xi_T\) such that
  \(e\circ t'^*(\pi)=\pi_T\circ\beta\), where \(\pi\) and \(\pi_T\) are the
  projections `normalizationQuotientπ` and \(\beta\) is
  `structurePushforwardBaseChange y ξ t`. Since \(t'^*\) is a left adjoint,
  \(t'^*(\pi)\) is an epimorphism, so \(e\) is unique: the clause says that
  \(\beta\) induces an isomorphism of the quotients.

For a geometric point \(t:\operatorname{Spec}\Omega\to S\), the last two
clauses identify the fibre of \(y_*Q\) at \(t\) with the global sections of
\(\xi_{t*}\mathcal O_{Z_t}/\mathcal O_{Y_t}\) on the geometric fibre, whose
dimension is Serre's invariant \(\delta\) of that fibre.

`NormalizationComponentsStatement` is Ngô 5.1.2 (2). It asserts that there
are a finite étale morphism \(e:S'\to S\) and a morphism \(g:Z\to S'\) with
\(e\circ g=y\circ\xi\) such that, for every algebraically closed field
\(\Omega\) in the universe of the schemes and every geometric point
\(s:\operatorname{Spec}\Omega\to S\), the base change
\(g_s:Z\times_S\operatorname{Spec}\Omega\to S'\times_S\operatorname{Spec}\Omega\)
is surjective and two points of the geometric fibre
\(Z\times_S\operatorname{Spec}\Omega\) have the same image under \(g_s\)
exactly when they lie in the same connected component.

## Comparison with the source

Both statements keep Ngô's hypotheses; no Noetherian hypothesis on \(S\) is
added.

Ngô states (2) as the existence of a sheaf \(\pi_0(Z/S)\), locally constant
for the étale topology, whose fibre at a geometric point \(s\) is the set of
connected components of \(Z_s\). His proof takes the sheaf represented by the
finite part \(S'\) of the Stein factorization \(Z\to S'\to S\), which is
finite étale because \(Z\to S\) is proper and smooth. The statement asserts
the existence of that finite étale \(S'\) together with the description of
its geometric fibres, which is what the sheaf records.

For (1) Ngô observes that \(Q\) is supported on \(Y\smallsetminus U\), which
is finite over each point of \(S\), so that the first cohomology of its
restriction to a fibre vanishes, and that the dimension of its global
sections on the fibre over \(s\) is the difference of the arithmetic genera
of \(Y_s\) and \(Z_s\), hence locally constant; he then applies the base
change theorem of D. Mumford, *Abelian varieties*, §5, Corollary 2, p. 50,
which is stated over a reduced Noetherian base. The statement here asks
neither for a reduced nor for a Noetherian base. Over a general base one can
argue that \(\xi\) is finite, that \(Q\) is flat over \(S\) and of finite
presentation (the map \(\mathcal O_Y\to\xi_*\mathcal O_Z\) is injective on
the reduced fibres, being an isomorphism over the dense open \(U_s\)), and
that its support is finite over \(S\), so that \(y_*Q\) is a finite flat
\(\mathcal O_S\)-module of finite presentation whose formation commutes with
base change.
