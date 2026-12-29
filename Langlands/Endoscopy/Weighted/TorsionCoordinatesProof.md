# An unramified torus position with adjoint coordinates

`Langlands.Endoscopy.Weighted.Unramified.torsionCoordinates` proves
[`TorsionCoordinatesStatement`](TorsionCoordinates.md). Let $F$ be a
nonarchimedean local field of characteristic zero and $D$ a reference diagram
with group $H$. Suppose $\varepsilon\in H(\bar F)$ has finite order prime to
the residue characteristic and an $F$-automorphism $\alpha$ of $H$ acts on
$H(\bar F)$ by conjugation by $\varepsilon$. Let $j\colon E\to H$ be the
connected fixed group of $\alpha$. Assume $E$ is quasi-split and has a
reductive integral model $M$. The theorem produces a
[`TorsionPosition`](TorsionPosition.md) of $\varepsilon$ and
[`AdjointCoordinates`](TorsionAlignment.md) on its axis relative to
$j(E(\bar F))$.

In *À propos du lemme fondamental pondéré tordu* (2009, §5.4, pp. 151–152),
Waldspurger uses an integral representative and an unramified diagram.
The proof of §5.3(iv) of his 2006 manuscript *L’endoscopie tordue n’est pas
si tordue, intégrales orbitales* (p. 60) chooses a maximal torus of the
connected centralizer and carries it to the reference torus by an element
of $H(F^{\mathrm{nr}})$. The first part below supplies that torus and
conjugator. The second part constructs the coordinates for the Library's
alignment argument using the simple roots of $E$.

## The torus position

1. [`TorsionCoordinatesTorus.exists_torus`](TorsionCoordinatesTorus.md)
   uses the finite order of $\varepsilon$ to show that $\alpha$ has finite
   order and hence that $E$ is connected reductive. This step only needs
   a positive exponent annihilating $\varepsilon$.
   It gives a maximally split maximal torus $t\colon T\to E$ with a reductive
   model $T_N\to M$, such that $j\circ t$ is a maximal torus of $H$ through
   $\varepsilon$.
2. [`diagramIntegralChamber`](DiagramIntegralChamberProof.md) applies to
   $M$, $t$ and $T_N$. It recovers quasi-splitness from the integral data
   and shows that $T$ splits over the maximal unramified extension. The proof
   thus has no separate use for the quasi-split hypothesis. With $\nu=0$
   the chamber theorem also gives
   Galois pinning data $d$ of $E$ and an isomorphism $e\colon T\cong T_d$
   with $d.\mathrm{inclusion}\circ e=t$. On $d$ the Galois action is the star
   action `pinningStar`.
3. The torus position uses $S=T_d$ and $s=j\circ d.\mathrm{inclusion}$. Its
   maximality and the membership of $\varepsilon$ are transported from
   $j\circ t$ through $e$, with `IsMaximalTorus.iso_comp_iff` and
   `torusGroupIso`. The latter is $e$ as an isomorphism of the underlying
   group schemes. The unramified splitting moves to $T_d$ by
   `IsSplitTorus.of_iso`.
4. [`TorsionCoordinatesConjugator.exists_conjugator`](TorsionCoordinatesConjugator.md)
   gives the conjugator
   $y$. It comes from a point over the maximal unramified extension and
   carries $s(T_d(\bar F))$ onto the reference torus $u(U(\bar F))$ of $D$.
   The reference torus splits there by
   `TorsionCoordinatesTorus.split_unramified` applied to its reductive model.

## The adjoint coordinates

`TorsionCoordinatesProof.nonempty_adjointCoordinates` builds the coordinates
for this position. Write $\psi\colon T_d(\bar F)\to H(\bar F)$ for the map on
points. It is injective because $s$ is a closed immersion, and it is
Galois equivariant.

- The axis is the centralizer of $\psi(T_d(\bar F))$. By
  `TorsionCoordinatesAxis.mem_range_of_forall_commute` it equals
  $\psi(T_d(\bar F))$, so $\psi^{-1}$ identifies it with $T_d(\bar F)$.
- The star action preserves the base, so `galois_mem_simpleRoots` shows
  that Galois permutes the simple roots. The simple roots are finite and
  linearly independent. The lemma
  [`TorsionCoordinatesAxis.exists_orbitCoordinates`](TorsionCoordinatesAxis.md) gives
  equivariant, jointly surjective coordinates on $T_d(\bar F)$, indexed by
  the Galois orbits of simple roots. For each orbit choose a root $\chi_i$
  and let $L_i$ be the fixed field of its stabilizer. At an embedding
  $\sigma|_{L_i}$ the coordinate of $b$ is $(\sigma\chi_i)(b)$. The common
  kernel therefore consists of the points where all simple roots are trivial.
- Composing with $\psi^{-1}$ gives the coordinates on the axis. Equivariance and
  surjectivity transfer through $\psi$. For the kernel condition,
  `TorsionCoordinatesAxis.commute_of_simpleRoots` shows that a point killed
  by every simple root commutes with all of $E(\bar F)$, hence with its
  image $j(E(\bar F))$.
