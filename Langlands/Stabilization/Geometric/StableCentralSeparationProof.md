# Separating central translates of the unipotent set by stable class functions

`Langlands.Stabilization.Geometric.stableCentralSeparation` proves
[`StableCentralSeparationStatement`](StableCentralSeparation.md). Let \(K\) be a
topological field of characteristic zero with continuous ring operations, \(M\) a
multiple group over \(K\) with centre \(C\) (`Centre`) and common central torus \(T\)
(`CentralTorus`), \(i\) a component index, and \(z,y\in C(K)\) with
\(y\notin T(K)\,z\) in \(M_i(K)\). This is a local separation lemma motivated
by James Arthur, *A stable trace formula III. Proof of the main theorems*,
Ann. of Math. 158 (2003), §2, p. 16 and §9, p. 130
(`arthur-stable-trace-formula-III`). The central translates in the independence
assertion there are indexed by classes in
\(Z(\bar G)_{S,\mathfrak o}=Z(G)_{S,\mathfrak o}Z_S/Z_S\).
The hypothesis on \(z,y\) expresses the corresponding local distinction
modulo \(T(K)\).

The Lean proof follows the route on the statement's page with two changes.
First, it uses the coefficient matrix \(B\) constructed using the Fitting
idempotent in `CentralClassSeparationProof.lean`. Second, it takes the trace
in \(\bar K\) and applies a \(K\)-linear retraction
\(\lambda\colon\bar K\to K\) of the inclusion. This avoids the need for
`Frame.inner`. The trace values on component \(i\) already lie in \(K\),
so the retraction preserves their distinction at \(z\) and \(y\).
The equalities in properties 2 and 3 hold in \(\bar K\) before \(\lambda\)
is applied. Continuity follows by evaluating at a universal point.

Write \(\bar K\) for `AlgebraicClosure K`. For a rational point \(x\) of a group,
\(\bar x\) is the geometric point `baseArrow K ≫ x` over `barSpec K`. For a
representation \(\sigma\), \(\bar\sigma(g)\in GL_N(\bar K)\) is the matrix
`geomMatrix σ g` of a geometric point \(g\).

## The function

* **Representation and coefficient matrix.** These are as in the one-component proof
  `centralClassSeparation` (see `CentralClassSeparationProof.md`), and the Lean text
  repeats those steps.
  - \(\sigma=q\gg\rho\), where \(q\colon M_i\to M_i/T\) comes from
    `affineNormalSubgroupQuotient` and \(\rho\) is a closed linear embedding from
    `affineLinearEmbeddingStatement`.
  - By the fibre description of the quotient, \(\sigma(t)=1\) for \(t\in T(K)\) and
    \(\sigma(z)\ne\sigma(y)\).
  - Central points have geometrically semisimple matrices, so
    \(D=\sigma(z)-\sigma(y)\) is not nilpotent
    (`CentralClassSeparation.not_isNilpotent_sub`).
  - `CentralClassSeparation.exists_mem_adjoin_trace_mul_ne_zero` gives
    \(B\in K[D]\) with \(\operatorname{tr}(BD)\ne0\).
* **Frame and retraction.** `MultipleGroup.isClass` provides a frame \(\psi\) of
  \(M\). `LinearMap.exists_leftInverse_of_injective` provides
  \(\lambda\colon\bar K\to K\), \(K\)-linear, with \(\lambda(a)=a\) for \(a\in K\).
* **Definition.** Let \(\bar B\) be the image of \(B\) in \(M_N(\bar K)\). Put
  \[
    \varphi(k,x)=\lambda\Bigl(\operatorname{tr}\bigl(\bar B\,
      \bar\sigma(\psi_{ik}(\bar x))\bigr)\Bigr).
  \]

## Commutation over \(\bar K\)

* **Geometric centre.** `Centre.represents` identifies the rational points of the
  centre with the points of `Langlands.GroupScheme.center`. A point of that
  subgroup functor commutes with every point after any base change. So for
  \(c\in C(K)\) the geometric point \(\bar c\) of \(M_k\) commutes with every
  geometric point \(g\) of \(M_k\), and \(\bar\sigma(\bar c)\) commutes with
  \(\bar\sigma(g)\).
* **The matrix \(\bar B\).** \(\bar\sigma(\bar c)\) is the image of \(\sigma(c)\)
  under \(K\to\bar K\) (`geomMatrix_rational`, from
  `MatrixRepresentation.affineMatrix_naturality`).
  - The image of \(K[D]\) is \(K[\bar D]\) (`AlgHom.map_adjoin`), where
    \(\bar D=\bar\sigma(\bar z)-\bar\sigma(\bar y)\).
  - \(\bar D\) commutes with every \(\bar\sigma(g)\), and hence so does \(\bar B\)
    (`Algebra.commute_of_mem_adjoin_of_forall_mem_commute`).

## Unipotent points stay unipotent (`geomMatrix_unipotent`)

Let \(u\in M_k(K)\) be unipotent and \(e=\psi_{ik}\). Then
\(\bar\sigma(e(\bar u))-1\) is nilpotent.

* `Descent.PolynomialPowers.of_map`, applied to the identity of \(M_k\) (a closed
  subgroup), gives a point \(Y\in M_k(K[X])\) whose specialization at each
  \(n\in\mathbb N\) is \(u^n\).
* Transport \(Y\) to \(\bar K[X]\) and apply \(e\) over the cover point given by the
  constants \(\bar K\to\bar K[X]\). This gives \(W\in M_i(\bar K[X])\).
* The local isomorphisms are natural (`LocalGroupIso.naturality`). Hence the
  specialization of \(W\) at \(X=n\) is \(e(\bar u^n)=e(\bar u)^n\)
  (`baseArrow_comp_specialize`).
* So the polynomial matrix \(P=\sigma(W)\) satisfies \(P(n)=V^n\) for every \(n\),
  where \(V=\bar\sigma(e(\bar u))\).
* Every iterated forward difference of order above the degrees of the entries of
  \(P\) vanishes. Evaluating \((V-1)^dV^n\) as such a difference shows that
  \(V-1\) is nilpotent (`isNilpotent_sub_one_of_powers`, with
  `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`).

## Continuity (`continuous_transport`)

Let \(H=M_k\), \(\Gamma=\Gamma(H)\) its coordinate ring and \(e=\psi_{ik}\). Let
\(A=\bar K\otimes_K\Gamma\), with the universal point \(U\in H(A)\) given by
\(\Gamma\to A\).

* Apply \(e\) to \(U\) over the cover point \(\bar K\to A\). Then put
  \(F=\operatorname{tr}\bigl(\bar B\,\sigma(e(U))\bigr)\in A\).
* For a rational point \(x\) with evaluation \(e_x\colon\Gamma\to K\), let
  \(s_x\colon A\to\bar K\) be \(a\otimes\gamma\mapsto a\,e_x(\gamma)\).
  - Along \(s_x\), \(U\) specializes to \(\bar x\) (`affineSchemePointEquiv_changeRing`
    and `baseArrow_comp_eq_changeRing`), and the cover point to the identity.
  - By naturality, the trace at \(x\) is \(s_x(F)\).
* On pure tensors, \(\lambda(s_x(a\otimes\gamma))=\lambda(a)\,e_x(\gamma)\). Hence
  \(\lambda(s_x(F))=e_x(\Phi)\) for the fixed function
  \(\Phi=(\lambda\otimes\mathrm{id})(F)\in\Gamma\).
* Evaluation at a fixed coordinate function is continuous for the rational-point
  topology (`AlgPoint.continuous_eval`, `affineSchemePointHomeomorph`,
  `rationalPointHomeomorph`). `Component.pointTopology` is this topology.

## The four properties

1. **Separation.** \(\psi_{ii}\) is the identity (`frame_self`, from `Frame.comp`).
   Hence \(\varphi(i,x)=\lambda(\operatorname{tr}(\bar B\,\overline{\sigma(x)}))
   =\operatorname{tr}(B\sigma(x))\) (`trace_map_mul`). Then
   \(\varphi(i,z)-\varphi(i,y)=\operatorname{tr}(BD)\ne0\).
2. **Geometric conjugacy modulo \(T\).** Apply the hypothesis to the frame \(\psi\).
   It gives \(g\,\bar a\,g^{-1}=\psi_{kl}(\overline{t\,b})\) for
   \(a\in M_k(K)\), \(b\in M_l(K)\) and \(t\in T(K)\).
   - Apply \(\psi_{ik}\) and use \(\psi_{ik}\circ\psi_{kl}=\psi_{il}\)
     (`Frame.comp`). Then
     \(\psi_{ik}(g)\,\psi_{ik}(\bar a)\,\psi_{ik}(g)^{-1}
     =\psi_{il}(\bar t)\,\psi_{il}(\bar b)\).
   - By `CentralTorus.compatible`, \(\psi_{il}(\bar t)\) is the geometric point of
     \(t\) in \(M_i\). Its matrix is \(\overline{\sigma(t)}=1\).
   - \(\bar B\) commutes with \(\bar\sigma(\psi_{ik}(g)^{-1})\). Cyclicity of the trace
     (`trace_mul_conj`) then gives
     \(\operatorname{tr}(\bar B\,\bar\sigma(\psi_{ik}(\bar a)))
     =\operatorname{tr}(\bar B\,\bar\sigma(\psi_{il}(\bar b)))\).
3. **Central translates of the unipotent set.**
   - By `Centre.compatible`, \(\psi_{ik}(\bar c)=\bar c\) in \(M_i\).
   - So
     \(\operatorname{tr}(\bar B\,\bar\sigma(\psi_{ik}(\overline{cu})))
     =\operatorname{tr}(\bar B\,\bar\sigma(\bar c)\,V)\) with
     \(V=\bar\sigma(\psi_{ik}(\bar u))\).
   - \(\bar B\,\bar\sigma(\bar c)\) commutes with \(V-1\), which is nilpotent. So the
     trace of their product is nilpotent (`Matrix.isNilpotent_trace_of_isNilpotent`),
     hence zero.
4. **Continuity** is `continuous_transport` for \(e=\psi_{ik}\). Each component is
   affine, since a connected reductive group is affine over the base.

The proof uses neither `Frame.inner` nor that \(T\) is an induced torus.
