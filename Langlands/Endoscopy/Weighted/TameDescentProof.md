# Proof of descent by the size of an inertia orbit

The theorem `tameDescent` proves `TameDescentStatement`: for a tame
frame $B$ of a nonarchimedean local field $F$ whose residue field is
identified with a finite field $k$ of characteristic $p$, every
$x\in F^{\rm sep}$ whose orbit under absolute inertia $I$ has size
prime to $p$ lies in `B.tameField`, the field generated over the
inertia fixed field $F^{\rm nr}$ by the chosen roots $\pi_e$
($p\nmid e$) of the uniformizer $\pi$.

The statement is the elementwise form of the description of the
maximal tame extension in Waldspurger, *Endoscopie et changement de
caractéristique*, §1.3, preprint p. 7. The proof below combines two
facts: every automorphism fixing the tame field lies in wild inertia
(step 4), and wild inertia is a normal subgroup of inertia such that
every neighbourhood of $1$ contains a $p$-power power $n^{p^a}$ of each
of its elements $n$ (step 5). For
the finite-level description of $G_1$ through
$\sigma\mapsto\sigma(\varpi)/\varpi$ on $G_0$ used in step 4, compare
Serre, *Local Fields*, Ch. IV, §2, Proposition 7 and its corollaries.

## Steps of the Lean proof

1. **Fixed points of a normal subgroup** (`smul_eq_of_not_dvd_card_orbit`).
   Let a group $G$ act on $X$, let $N\trianglelefteq G$, and suppose
   that for each $n\in N$ some power $n^{p^a}$ fixes every point of the
   orbit $G\cdot x$. If $p\nmid|G\cdot x|$, then $N$ fixes $x$. The
   image of $N$ in the permutations of $G\cdot x$ is a $p$-group, so it
   has a fixed point $g\cdot x$
   (`IsPGroup.nonempty_fixed_point_of_prime_not_dvd_card`); as $N$ is
   normal, $g n g^{-1}\in N$ fixes $g\cdot x$, so $n$ fixes $x$.

2. **Residue characteristic** (`ringChar_residue_eq`). The residue
   identification of the field frame gives
   `ringChar 𝓀[F] = ringChar k`.

3. **A congruence for inertia** (`residue_eq_one_of_inertia`). Let
   $\sigma\in I$, let $w\in F^{\rm sep}$ have valuation $1$, let $z$ be
   integral, and suppose $\sigma(w)=w\,z^{p^a}$. Since $\sigma$ acts
   trivially on the residue field (`mem_separableInertia_iff`), the
   residues satisfy $\bar w=\bar w\,\bar z^{p^a}$ with $\bar w\neq 0$,
   so $(\bar z-1)^{p^a}=\bar z^{p^a}-1=0$ in characteristic $p$. Hence
   $z-1$ lies in the maximal ideal of the integers of $F^{\rm sep}$.

4. **The fixing group of the tame field lies in wild inertia**
   (`mem_localWildInertia`). Let $\sigma$ fix `B.tameField`. It fixes
   $F^{\rm nr}$, so $\sigma\in I$ (`fixingSubgroup_inertiaFixedField`).
   By `Ramification.Local.absoluteUpperWildInertia`, it suffices to show
   that for every finite Galois subextension $L/F$ the restriction
   $\sigma|_L$ lies in the first lower ramification group of $L/F$.
   The restriction lies in the inertia group $G_0(L/F)$. Choose a
   uniformizer $\varpi$ of $L$ and put $u=\sigma(\varpi)/\varpi$, a unit
   of $L$. Write $\pi c=\varpi^n$ with $c$ a unit and $n\ge 1$, and
   $n=p^a e_0$ with $p\nmid e_0$. The chosen root $\rho=\pi_{e_0}$
   satisfies $\rho^{e_0}=\pi$ and is fixed by $\sigma$. The element
   $w=\varpi^{p^a}\rho^{-1}$ satisfies $w^{e_0}=c$, so it has valuation
   $1$, and $\sigma(w)=w\,u^{p^a}$. Step 3 gives $u\equiv 1$ modulo the
   maximal ideal of the separable closure, hence modulo that of $L$,
   because the inclusion of integers maps units to units. So
   $\sigma|_L$ lies in the kernel of
   `GaloisCohomology.Local.inertiaToResidueUnits`, which
   `GaloisCohomology.Local.ker_inertiaToResidueUnits` identifies with
   the first lower ramification group.

5. **Conclusion** (`tameDescent`). Let $N$ be wild inertia
   `Ramification.Local.localWildInertia F (SeparableClosure F)` viewed
   as a subgroup of $I$; it is normal. The orbit $I\cdot x$ is finite,
   because its cardinality is not divisible by $p$ and so is nonzero.
   The field $E=F(I\cdot x)$ is therefore finite over $F$, and its
   fixing subgroup is an open neighbourhood of $1$
   (`IntermediateField.fixingSubgroup_isOpen`). For $n\in N$,
   `Ramification.Local.exists_pow_mem_of_mem_localWildInertia` gives
   $a$ with $n^{p^a}$ in this fixing subgroup, so $n^{p^a}$ fixes every
   point of $I\cdot x$. Step 1 shows that $N$ fixes $x$. By step 4,
   every $\sigma$ fixing `B.tameField` lies in $N$ and therefore fixes
   $x$. By the infinite Galois correspondence
   (`InfiniteGalois.fixedField_fixingSubgroup`), $x$ lies in
   `B.tameField`.
