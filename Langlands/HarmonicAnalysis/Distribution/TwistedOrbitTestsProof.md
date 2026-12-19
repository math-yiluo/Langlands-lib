# One test per orbit for distributions transforming by a character

The theorem `Langlands.HarmonicAnalysis.Distribution.twistedOrbitTests`
proves `TwistedOrbitTestsStatement.{u, v}`, the conjunction of
`TransitiveCharacterTestStatement` (proved by `transitiveCharacterTest`) and
`FiniteOrbitCharacterTestsStatement` (proved by
`finiteOrbitCharacterTests`). The group and space universes stay
independent and no hypothesis is added. Here $G$ is a locally compact,
sigma-compact nonarchimedean group acting continuously on a locally
compact, totally disconnected Hausdorff space $X$, and
$\omega:G\to\mathbf C^\times$ is a locally constant character. A
distribution $D$ transforms by $\omega$ when
$D(f\circ(x\mapsto gx))=\omega(g)D(f)$ for every $g$ and every test $f$.
The helpers are in the namespace `TwistedOrbitTestsProof`.

## The transitive case

`transitive_test` treats a transitive action. If $X$ is empty, the only
test is $0$, every distribution is $0$, and the test $0$ works. Otherwise
fix $x_0\in X$.

1. Since $\omega$ is locally constant, its kernel is an open neighbourhood
   of $1$. The Library theorem `Langlands.compactOpenSubgroupBasis` gives a
   compact open subgroup $K\subseteq\ker\omega$.
2. The orbit $O=Kx_0$ is the image of $K$ under $g\mapsto gx_0$. It is
   compact, as a continuous image of a compact set. It is open by Mathlib's
   open mapping theorem for actions, `isOpenMap_smul_of_sigmaCompact`,
   which applies because $X$ is a Baire space. So the indicator
   $\mathbf 1_O$ is a test function; it is the chosen test.
3. Let $D$ transform by $\omega$ with $D(\mathbf 1_O)=0$. Its restriction
   $F$ to $O$ is $D$ composed with extension by zero. Since $\omega$ is
   trivial on $K$, $F$ is invariant under the transitive action of $K$ on
   $O$; the pushforward identity is
   `FiniteOrbitVanishingProof.extension_dual_pushforward`. As a subgroup,
   $K$ is nonarchimedean (`nonarchimedeanGroup_subgroup`: intersect an open
   subgroup of $G$ with $K$), locally compact because it is open, and
   sigma-compact because it is compact. The space $O$ is compact.
4. `homogeneousIndicatorProportionality` applied to $K$ acting on $O$ shows
   that $F(\mathbf 1_V)$ is a rational multiple of
   $F(\mathbf 1_O)=D(\mathbf 1_O)=0$ for every nonempty compact clopen
   $V\subseteq O$. A test function is a finite linear combination of the
   indicators of its nonzero level sets
   (`eq_zero_of_characteristic_eq_zero`), so $F=0$. Equivalently, $D$
   kills every test vanishing outside $O$, since such a test is the
   extension by zero of its restriction
   (`FiniteOrbitVanishingProof.exists_extension_eq`).
5. Translation (`restrictOpen_preimage_eq_zero`): for $g\in G$ write a test
   $\psi$ vanishing outside $g^{-1}O$ as $\psi=\chi\circ(x\mapsto gx)$ with
   $\chi=\psi\circ(x\mapsto g^{-1}x)$. Then $\chi$ vanishes outside $O$, so
   $D(\psi)=\omega(g)D(\chi)=0$. Hence the open restriction of $D$ to
   $g^{-1}O$ is zero. By transitivity every $x\in X$ lies in some
   $g^{-1}O$, namely for $g$ with $gx=x_0$. The Library theorem
   `openRestrictionLocality` with the empty set then gives that $D$ is
   supported on $\emptyset$, that is $D=0$.

## Finitely many orbits

`finite_orbit_tests` uses strong induction on the number $n$ of orbits in a
closed invariant set $C$, counted in the ambient orbit quotient. It shows
that there are at most $n$ tests detecting the distributions supported on
$C$ and transforming by $\omega$. For empty $C$ the empty family works,
since a distribution supported on $\emptyset$ is zero.

For nonempty $C$,
`FiniteOrbitVanishingProof.exists_relOpen_orbit_of_finite_image` gives an
orbit $Gy$ that is relatively open in $C$, and
`FiniteOrbitVanishingProof.remove_relOpen_orbit` shows that $C\setminus Gy$
is closed and invariant and has fewer orbits. Induction gives a family $s$
for $C\setminus Gy$, of size at most the number of its orbits. The
family for $C$ is $s$ with one more test $f_0$, which is supplied by
`exists_orbit_test`:

* View $Gy$ as an open subset $O$ of the closed invariant subspace $C$.
  With the induced action, $O$ is a transitive space satisfying all the
  hypotheses of the transitive case, so `transitive_test` gives a test
  $\varphi$ on $O$.
* Extend $\varphi$ by zero to $C$ and lift it to $X$ by
  `SchwartzBruhat.closedRestrictionSurjective`; the lift is $f_0$.
* For $D$ supported on $C$ transforming by $\omega$,
  `FiniteOrbitVanishingProof.exists_descent` gives a distribution $E$ on
  $C$ with $E(f|_C)=D(f)$. Then `descent_pushforward` and
  `extension_dual_pushforward` show that $E$ and its restriction to $O$
  transform by $\omega$. If $D(f_0)=0$, the restriction to $O$ vanishes on
  $\varphi$, hence is zero. Every test vanishing on $C\setminus Gy$
  restricts to $C$ as an extension by zero from $O$, so
  $D$ is supported on $C\setminus Gy$.

A distribution supported on $C$, transforming by $\omega$ and vanishing on
$f_0$ and on $s$, is therefore supported on $C\setminus Gy$ and vanishes on
$s$, hence is zero. The new family has at most $|s|+1\le n$ elements.
The tests depend only on $C$, $\omega$ and the choices of orbits, not on
the distribution.

## Provenance

The statement's page gives the motivation, the local orbital quotient for
geometric distributions in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1 (2016). The argument is an internal
derivation from Library results. The induction and the descent to a
relatively open orbit follow the module
`Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning`. A nonzero
orbital distribution, used there, is replaced by the single test of the
transitive case. The finite decomposition into indicators of level sets
repeats a private lemma of that module.
