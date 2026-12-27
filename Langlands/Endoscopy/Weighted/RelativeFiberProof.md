# Proof of descent on the inner quotient with independent compact subgroups

The theorem `relativeFiber` proves
[`RelativeFiberStatement`](RelativeFiber.md). It applies
`relativeFiber_of_inputs` to the proofs [`raoCover`](RaoCoverProof.md) of
[`RaoCoverStatement`](RaoCover.md), [`relativeParabolic`](RelativeParabolicProof.md) of
[`RelativeParabolicStatement`](RelativeParabolic.md) and
[`relativeWeightDescent`](RelativeWeightProof.md) of [`RelativeWeightStatement`](RelativeWeight.md).
The theorem `relativeFiber_of_inputs` derives the statement from these three
statements using the face sections supplied by `faceSections`, the proof of
`FaceSectionsStatement` in [`FaceSectionsProof`](FaceSectionsProof.md).

The argument is the one indicated on the page of the statement, after
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. The relative weight expands the ambient weight into
finitely many terms, and each term is a parabolic term on the inner quotient.

## The proof of `relativeFiber_of_inputs`

Fix the data of the statement and an outer representative $g$.

1. **Regularity of the data.** The homomorphism $j$ is continuous, being
   the composite of the topological isomorphism $q$ with the inclusion of
   $H$. The character $\omega=P.\omega$ is locally constant because it is trivial on
   the open subgroup $U.K$, hence constant on every coset $xU.K$.

2. **One system of separating functions.** The expansion part
   `RelativeExpansionStatement` of `RelativeWeightStatement`, applied to
   $R',R,b,a$ and the compatibility of the restricted roots, gives
   functions $f_Q$ such that for every choice of face sections, of heights
   $K,H$ with positive orthogonal negatives, and of compatible modifications,
   $$\mathrm{twistedWeight}_{R',b}(\mathrm{modified}_b(K,\beta,ct))
     =\sum_{Q\in\mathrm{faces}(R',b)}\ \sum_{L\in D_0.\mathrm{support}(Q)}
       d_b(Q,L)\,\mathrm{relativeWeight}(K,H,\alpha,t,Q,D_0.\mathrm{selected}(Q,L),f_Q),$$
   where $d_b(Q,L)$ is `dDescent b (centralSpace (leviRoots R' Q)) a L`. The
   functions $f_Q$ do not depend on the heights, so the expansion can be
   used at every point of the inner quotient at once.

3. **Each term is a parabolic term.** Let $\mathcal L$ be the set of functions
   of the parameter $h$ (with values functions on $A\backslash D$) that agree
   near one in general position with a member of the complex span of
   `parabolicTerms S A σ P.δ`. It is a complex submodule (the local
   `nearSpace`), since finitely many generic equalities hold simultaneously.
   It therefore suffices to show that, for every face $Q$ and every $L$ in the
   support, the function
   $h\mapsto$ `relativeIntegrand P C g A Q (D₀.selected Q L) (f Q) α t h`
   lies in $\mathcal L$. By the second part of `FaceSectionsStatement`, the
   selected set $V=D_0.\mathrm{selected}(Q,L)$ is a face of $(R,a)$.
   At $Q$ and $V$, `RelativeRaoFace` supplies parabolic measures $J$ with
   right quotient measure $\sigma$, the laws `OnFace`, the radical of $J$ in
   the kernel of $\omega\circ j$, a Levi orbit $W_0$ with character
   $\omega\circ j\circ J.P.i$ and stabilizer containing the left subgroup
   $A_0$ of $J$, a parabolic motion $U_1$ with right invariant Levi Haar
   measure, an orbit measure $\nu$ with $\nu.\nu=J.l.\nu$ and components,
   the matching generic point, `RaoGeometry` for $U_1$ and $W_0$, and the
   generic point, Levi control, Jacobian and retained weight conditions.

   * The character $W_0.\omega$ is locally constant, as the composite of
     the locally constant $\omega$ with the continuous maps $j$ and $J.P.i$,
     and it is unitary because $\omega$ is.
   * The unipotent radical $U_1.D.P.U$ of the smaller motion lies in the
     kernel of $W_0.\omega$. `RaoGeometry` identifies it with the image under
     a closed embedding $j_1$ of the dynamic unipotent points of a
     cocharacter. The kernel of the locally constant character
     $W_0.\omega\circ j_1$ is open, and
     `Langlands.BruhatTits.RationalPoints.unipotentPoints_le_openKernel`
     puts these points in it.
   * For every Schwartz–Bruhat test $\varphi$ on the twisted space of the
     Levi, `RaoCoverStatement` applied to $U_1$ and to $W_0$ with test
     $\varphi$ (locally constant and compactly supported) gives the cover of
     the restriction of this orbit to $A_0$ with measure $\nu.\nu=J.l.\nu$.
     `RaoGeometry` uses only the point, the scalar and the weight of the
     orbit, so it holds for every test.
   * `RelativeParabolicStatement`, applied to the restricted orbit and the
     covers for all tests, gives a member of
     `parabolicTerms S A J.r.ν P.δ` agreeing near one in general position
     with the relative integrand. Since $J.r.\nu=\sigma$, it is a member of
     `parabolicTerms S A σ P.δ`.

   Hence $\omega(g)\sum_Q\sum_L d_b(Q,L)\cdot
   \mathrm{relativeIntegrand}(\dots)$ lies in $\mathcal L$.

4. **Comparison with the fiber.** Take a member $u$ of the span and the
   generic equality of step 3, and intersect with the generic set where the
   ambient weight is the modified weight on the support of the test. At such
   $h$ and a point of the inner quotient with representative $x$, the fiber
   `outerFiber q (P.integrand h) g` is
   $P.f(B.\mathrm{conj}(j(x)g)(P.p\,h))\,\omega(j(x)g)\,P.v_h(j(x)g)$.
   If the test vanishes there, both sides vanish. Otherwise the weight is the
   modified weight of the height $C.K(j(x)g)$, and the expansion of step 2
   with $H=C.H(x)$ applies, the positivity being the hypothesis on $C.K$ and
   the field `positive` of $C$. Writing
   $\omega(j(x)g)=\omega(j(x))\,\omega(g)$ and distributing over the double
   sum, the two sides agree term by term.

The descent coefficients and $\omega(g)$ are independent of $h$. The data
of `RelativeRaoFace` are chosen before $g$, so the same face data serve
for every outer representative.
