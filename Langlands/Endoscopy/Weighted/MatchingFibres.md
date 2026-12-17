# Fibres of the descent parametrization of matching Levi classes

`Langlands.Endoscopy.Weighted.MatchingFibreStatement` states the fibre
count of W4 §5.4, p. 153, for the family $\phi(y,X)$ that parametrizes the
rational Levi classes in a matching stable class. It is stated for a
family in a twisted space with the conjugacy properties that the count uses,
listed in the structure `Langlands.Endoscopy.Weighted.DescentFamily`.

## The family

Let $G$ be a group acting on a twisted space $\tilde G$ through
`B : TwistedSpace G X`, with right conjugation $x^{-1}px$, and let $M\le G$.
A descent family consists of an index set $\Xi$ of pairs $q$, a component
map `index` $:\Xi\to Y$, a map $\phi:\Xi\to\tilde G$ and two families of
subgroups $N_i\le I_i$ of $G$ for $i\in Y$. `DescentFamily B M index ϕ I N`
requires:

- `le`, `le_levi`, `normal`: $N_i\le I_i\le M$ and $N_i$ is normal in $I_i$;
- `conj`: if $\phi(q)$ is $M$-conjugate to $\phi(p)$, then $q$ and $p$ have
  the same component $i$ and $\phi(q)$ is $I_i$-conjugate to $\phi(p)$;
- `separates`: two members with the same component $i$ that are
  $N_i$-conjugate are equal;
- `covers`: for $p$ of component $i$ and $g\in I_i$, the conjugate
  $g^{-1}\phi(p)g$ is $N_i$-conjugate to some $\phi(q)$ of component $i$;
- `centralizer_le`: $Z_M(\phi(p)) = Z_G(\phi(p))\cap M$ is contained in
  $I_i$ for the component $i$ of $p$.

So, for each component $i$, the members of component $i$ form a system of
representatives of the $N_i$-conjugacy classes contained in the
$I_i$-conjugacy classes of these members, and $M$-conjugacy of members
reduces to $I_i$-conjugacy. The index set can be empty.

## The statement

Let `connected q` be $Z_G(\phi(q))\cap N_i$ for the component $i$ of $q$,
and let `surviving` be a predicate on components. Write $c$ for
`Nat.card {j // surviving j}`. Suppose $[I_i:N_i]=c$ for every surviving
component $i$. The statement asserts, for every $p$ of component $i$:

$$
\#\{q\in\Xi : \phi(q)\sim_M\phi(p)\}\cdot
[Z_M(\phi(p)) : Z_G(\phi(p))\cap N_i] = [I_i : N_i],
$$

and, when $i$ is surviving,

$$
\#\{q\in\Xi : \text{index}(q)\text{ surviving},\ \phi(q)\sim_M\phi(p)\}\cdot
[Z_M(\phi(p)) : Z_G(\phi(p))\cap N_i] = c .
$$

Cardinalities are `Nat.card` and indices are `Subgroup.relIndex`, so an
infinite cardinality or index is $0$. No finiteness hypothesis is made.
The identity follows from the group theory of the family: the members
$M$-conjugate to $\phi(p)$ correspond to the $N_i$-orbits in the
$I_i$-orbit of $\phi(p)$, that is, to the double cosets
$N_i\backslash I_i/S$ with $S=Z_G(\phi(p))\cap I_i$, and since $N_i$ is
normal in $I_i$ there are $[I_i:N_i]/[S:S\cap N_i]$ of them.

## Source and application

The source is J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), `waldspurger-2009-twisted-weighted-fl`,
SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§5.4, pp. 152–153. There $\Xi$ is the set of pairs $(y,X)$ with
$y\in\dot Y_\eta$ and $X\in\Xi[y]$, a set of representatives of the
$M_{y\eta y^{-1}}(F)$-conjugacy classes in the stable class of
$\mathfrak m_{y\eta y^{-1},\mathrm{sc}}(F)$ attached to $\bar Y$, and
$\phi(y,X)=\exp(\bar\psi[y]^{-1}(X^*_Z+X))\,y\eta y^{-1}$. For the
application take $G=G(F)$, $\tilde G=\tilde G(F)$, $M=M(F)$,
$I_y=I_{y\eta y^{-1}}(F)$ with $I_{\eta}=Z_M^\theta M_\eta$, and
$N_y=M_{y\eta y^{-1}}(F)$. The surviving components are the
$y\in\dot Y_\eta^{\tilde K_M}$, whose $M(F)$-class of $y\eta y^{-1}$ meets
$\tilde K_M$, and $c$ is their number. The second identity is the count
stated on p. 153: the number of $(y',X')$ with surviving $y'$ and
$\phi(y',X')$ conjugate to $\phi(y,X)$ under $M(F)$ is
$c\,[Z_M(\phi(y,X))(F):M_{\phi(y,X)}(F)]^{-1}$.

W4 derives the count from §3.11 and Lemma 5.6 (iii), (iv) of
J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue*. In the
2006 manuscript of that work, `waldspurger-endoscopie-tordue-2006-manuscript`,
SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`,
Lemma 3.8 gives the conjugacy criterion through $I_{y\eta y^{-1}}(F)$,
which is `conj`, and §3.11, p. 41, counts the fibre by the double cosets
above. The equality $[I_{y\eta y^{-1}}(F):M_{y\eta y^{-1}}(F)]=c$ for
surviving $y$ is the hypothesis on `surviving`; in the source it comes from
the hyperspecial computations of §5 of that work. The identification of the
connected centralizer $M_{\phi(y,X)}(F)$ with
$Z_G(\phi(y,X))\cap M_{y\eta y^{-1}}(F)$ is the hypothesis on
`connected`: the centralizer of the regular element in the connected
group $M_{y\eta y^{-1}}$ is a maximal torus. Verifying the fields of
`DescentFamily` for the actual family is separate from this statement.
