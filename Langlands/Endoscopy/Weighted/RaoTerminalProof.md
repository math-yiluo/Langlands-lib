# The terminal height after the radical change of variables: proof

`Unramified.raoTerminal` proves
[`RaoTerminalStatement`](RaoTerminal.md), the conjunction of
`ParabolicInverseStatement` and `RaoMatchingStatement`. The two parts are
`Unramified.parabolicInverse` and `Unramified.raoMatching`. This is the
step of Moeglin–Waldspurger II.1.5 that recovers the terminal height in the
unipotent coordinates.

## Levi conjugation on the radical

Let `P : ParabolicChart B C` and write $i$ for the embedding of the Levi
group $M$, $j$ for the map of Levi points and $U$ for the radical. The
following declarations are in the namespace
`Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart`.

- `levi_conj_mem`: for $m\in M$ and $u\in U$, $i(m)\,u\,i(m)^{-1}\in U$.
  Choose a Levi point $y$. The adjoint actions $\mathrm{ad}(j(y))$ and
  $\mathrm{ad}(j(m\cdot y))$ both preserve $U$ (the field `adU`), and since
  $j(m\cdot y)=i(m)\,j(y)$, the second is the first followed by conjugation
  by $i(m)$ (`TwistedSpace.ad_left`). Applying this to
  $\mathrm{ad}(j(y))^{-1}(u)$ gives the claim.
- `leviConjU m` is $u\mapsto i(m)\,u\,i(m)^{-1}$ on $U$, and `leviEquivU m`
  is the same map as a permutation of $U$, with inverse `leviConjU m⁻¹`.
- `commutator_conj`: the commutator at a conjugate Levi point is conjugate to
  the original one,
  $$c_{m^{-1}ym}(u)=i(m)^{-1}\,c_y\bigl(i(m)\,u\,i(m)^{-1}\bigr)\,i(m).$$
  Both sides are compared after right translation of $j(m^{-1}ym)$, using
  `conj_U` (the commutator is characterized by $u^{-1}j(y)u=j(y)\,c_y(u)$),
  `conj_i` (conjugation by $i(m)$ moves $j(y)$ to $j(m^{-1}ym)$), the private
  lemma `conj_right_eq` (conjugating a right translate conjugates the
  translating element) and injectivity of right translation.
- `bijective_commutator_conj_iff`: hence $c_{m^{-1}ym}$ is bijective if and
  only if $c_y$ is.

## Measurable inversion: `parabolicInverse`

`measurable_inverse_of_continuous` shows that if $\Phi$ is a continuous
bijection of a second countable, locally compact Hausdorff space $Z$ with
inverse $\Psi$, then $\Psi$ is Borel measurable. An open set $O\subseteq Z$
is locally compact and second countable, hence $\sigma$-compact, so
$\Psi^{-1}(O)=\Phi(O)$ is a countable union of compact sets, which are
closed.

In `parabolicInverse`, if $c_{m_0^{-1}pm_0}$ is bijective, then $c_p$ is
bijective by `bijective_commutator_conj_iff`, and so is the commutator at
every point $m^{-1}pm$ of the orbit, which is the value of `cosetOrbit` at
the coset of $m$. Let $\Phi(q,u)=(q,c_q(u))$ on $A\backslash M\times U$. It
is continuous, since it is a component of `ParabolicMeasures.change`, which
is continuous by `ParabolicMeasures.continuous_change`. The space
$A\backslash M\times U$ is Hausdorff (`leftQuotient_t2Space`, using that $A$
is closed), second countable (the quotient map is open) and locally compact
(`leftQuotient_locallyCompactSpace`, and $U$ is closed in $G$). The fibrewise
inverse $\Psi(q,w)=(q,c_q^{-1}(w))$ is therefore measurable, and its second
component is the required map $g$.

## The radical change of variables

Write $\rho_z(n)=(z^{-1}nz)^{-1}n$ for `radicalChange R.χ z`.

- `RadicalOrbit.conj_eq_mul_radicalChange` in `DensityPieceProof`: $n^{-1}zn=z\,\rho_z(n)$, by direct calculation in
  the group.
- `bijective_radicalChange` (private): if $\xi$ is compatible and
  $\det(1-T_b)\ne0$, then $\rho_{a(b)\xi}$ is bijective. The proof is that
  of the private lemma `RadicalOrbit.map_of_compatible` in the module
  `RadicalTermsProof`. Compatibility gives a unipotent $U$ commuting with
  $T_b$ that represents the action of $\xi^{-1}$ on the radical, so
  `RadicalNormalization.det_one_sub_mul` gives
  $\det(1-UT_b)=\det(1-T_b)\ne0$. The first assertion of
  `radicalChangeStatement` then gives bijectivity.

## The matching: `raoMatching`

Fix the data of `RaoMatchingStatement`, in particular the model
`Z : RaoModel U P V`, the reference `J` with `J.f = V.marginal`, surjectivity
of `V.s`, the gallery `T` adapted at $0$, and the function `f`.

1. *The radical identification is bijective.* Since
   $(V.s\,n)=Z.j(n)$ and $Z.j$ is a closed embedding, `V.s` is injective;
   it is surjective by hypothesis.
2. *The orbit measure is nonzero.* If `U.ν = 0`, then
   `dy × (ν × du) = 0`, so its image `Q.D.marginal` under `J.f` is zero
   (`J.measure`), contradicting `J.positive`.
3. *Eventual facts in $b$.* Near $1$ in `positions F S`, `radicalRoots` gives
   $\det(1-T_b)\ne0$, and the hypothesis on `Q.p` together with `Z.shift`
   gives $j(p_b)=a(b)\cdot\mathrm{base}$, where $p_b$ is `Q.p b`.
4. *Almost everywhere facts in $x$.* For every $b$ and almost every $x$:
   `Z.orbit`, `Z.commute b`, and compatibility of `U.ξ x` (from `W.onOrbit`
   and `U.compatible`).
5. *The commutator is the radical change.* Under the facts of steps 3 and 4,
   with $y'=r(x)^{-1}p_b\,r(x)$ the conjugate by `V.r x`,
   $$c_{y'}(V.s\,n)=V.s\bigl(\rho_{a(b)\xi(x)}(n)\bigr).$$
   First $j(y')=\mathrm{origin}\cdot Z.j(a(b)\xi(x))$. This uses `conj_i`,
   `descent_conj_left` in `DescentParametrizationProof`, the commutation of `V.r x` with
   $a(b)$, `Z.orbit`, `B.commute`, `Z.central` and `B.right_mul`. Conjugating
   $\mathrm{origin}\cdot Z.j(k)$ by $Z.j(g)$ gives
   $\mathrm{origin}\cdot Z.j(g^{-1}kg)$, again by `Z.central`. Then
   `RadicalOrbit.conj_eq_mul_radicalChange` identifies both sides after right translation by $j(y')$.
6. *A bijective commutator on the orbit.* By steps 1, 5 and
   `bijective_radicalChange`, $c_{y'}\circ V.s=V.s\circ\rho$ is a composite
   of bijections, so $c_{y'}$ is bijective. By step 2 the almost everywhere
   set of step 4 is nonempty, so for $b$ eventually some point of the orbit
   of $p_b$ has a bijective commutator.
7. *The height function.* For each $b$ with such a point, apply
   `parabolicInverse` to get a measurable fibrewise inverse $k_b$ and put
   $g_b(w)=T.v_{\mathrm{last}}(k_b(w))$. Otherwise put $g_b=0$. Each $g_b$
   is measurable, since $T.v_{\mathrm{last}}$ is continuous, and whenever
   the inverse exists $g_b(q,c_q(u))=T.v_{\mathrm{last}}(u)$.
8. *Invariance of the last height.* For $l$ with $i(l)\in K$,
   $T.v_{\mathrm{last}}(i(l)^{-1}u\,i(l))=T.v_{\mathrm{last}}(u)$. Adaptedness
   at $l^{-1}$ gives a constant $c$ with
   $T.v_j(i(l^{-1})\,n\,k)=c\,T.v_j(n)$. Taking $j=0$, $n=1$ and $k=i(l)$,
   and using that the height of index $0$ is one on $U$, gives $c=1$.
9. *Matching.* For $b$ eventually and almost every $p=(y,x,n')$ with
   $J.f(p)\in J.L$, `J.inside` gives $x\in W.T$. By bijectivity choose $n$
   with $n'=\rho_{a(b)\xi(x)}(n)$, and let $l$ be `V.l y`. By
   `TwistedSpace.conj_mul`, `commutator_conj` and step 5, `V.marginal p` is
   $(q,c_q(u))$, where $q$ is the coset of $r(x)\,l$ and
   $u=i(l)^{-1}(V.s\,n)\,i(l)$. Hence by steps 7 and 8
   $g_b(V.\mathrm{marginal}\,p)=T.v_{\mathrm{last}}(Z.j\,n)$, which is
   $f_b(e((x,z),n'))$ by the hypothesis on $f$. The almost everywhere
   statement in $x$ lifts to the product measure through the quasi-measure
   preserving projections.
10. *Terminal formula.* Adaptedness at $0$ gives the first conjunct of
    `T.terminal Q id J.L g`. The second requires that, for $b$ eventually,
    for `Q.D.product`-almost every $(q,u,k)$,
    $$(q,c_q(u))\in J.L \implies g_b(q,c_q(u))=T.v_{\mathrm{last}}(u).$$
    For the $b$ supplied by step 6, the inverse in step 7 gives this equality
    for every $(q,u,k)$, independently of membership in $J.L$. This proves
    the required almost-everywhere implication.
