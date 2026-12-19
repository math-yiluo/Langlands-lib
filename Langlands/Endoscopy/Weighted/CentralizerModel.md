# The connected centralizer of a prime-to-`p` twisted point

This file sets up the objects at the start of Waldspurger, *À propos du
lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3, p. 142.
They are the connected centralizer \(G_\eta\) of a point \(\eta\) of the
twisted Levi coset \(\tilde K_M\) of finite order prime to \(p\), and the
good position of its hyperspecial subgroup \(K_\eta=K\cap G_\eta(F)\). The
setting is a `TwistedLeviModel B U m`. Its fields give the reductive
integral models of \(G\) and of the Levi \(M\) (`m : M ⟶ G`), the
algebraic automorphism `δ` of \(G\) that acts as `B.ad U.origin` on
rational points, and the automorphism `δM` of \(M\) that `δ` restricts to.
This file defines structures and one statement. It proves no existence
result.

## The point and its centralizer

The file uses `TwistedSpace.ad_left` from
`Langlands.Endoscopy.TwistedSpaceChart`, which proves
\(\mathrm{Ad}(x\cdot\delta)=\mathrm{Int}(x)\circ\mathrm{Ad}(\delta)\) in any
twisted space.

`CentralizerPoint T i j` is a point \(\eta=x\cdot\delta\) of the twisted
Levi coset with the following fields.

- `realization`: a realization `i`, `j` of the twisted space in a
  topological group `H`, in which the order of \(\eta\) is read.
- `x`, `integral`: a rational point \(x\) of \(M\) in the integral points
  of the model of \(M\), that is, in \(K_M\).
- `finite`: some positive power \(j(\eta)^n\), with \(n\) prime to the
  residue characteristic, is \(1\). This is the condition
  \(\eta\in\tilde M(F)_{p'}\).
- `fixed`, `fix`, `represents`, `smooth`, `affine`: a smooth affine group
  scheme `fixed` with a morphism `fix` to \(G\). It represents the subgroup
  functor of \(G\) fixed by the algebraic automorphism
  \(\mathrm{Ad}(\eta)=\mathrm{Int}(x)\circ\delta\), so `fixed` is the full
  centralizer \(G^\eta\).

In namespace `CentralizerPoint`:

- `point` is \(\eta\) as an element of the twisted space.
- `adjoint` is \(\mathrm{Ad}(\eta)\) as an automorphism of \(G\).
- `mapEquiv_adjoint` proves that `adjoint` acts on rational points as
  `B.ad point`. It uses `TwistedSpace.ad_left`, the field `origin` of the
  model and `rationalPoints_map_innerIso`.
- `D` is the identity component of `fixed`. This is Waldspurger's
  \(G_\eta\), written \(D\) here. An instance makes the underlying scheme
  of `D` affine, since `fixed` is affine over \(F\).
- `incl : D ⟶ G` is the inclusion.

## Good position

Waldspurger deduces from Lemma 5.4(ii) of his memoir *L'endoscopie tordue
n'est pas si tordue* (Mem. Amer. Math. Soc. 908, 2008) that \(G_\eta\) is
unramified, that \(K_\eta\) is hyperspecial, and that there is a Borel
pair \((B_{M_\eta,*},T^*)\) of \(M_\eta\), defined over \(F\), such that
\(K_\eta\) fixes a hyperspecial point in the apartment of the largest split
subtorus of \(T^*\). `CentralizerModel P` records these data as follows.

- `torus`, `t`, `maximal`: a maximal torus \(T^*\) of \(D\) that is
  maximally split (`IsMaximallySplitMaximalTorus` from
  `Langlands.Geometry.Building.KPZeroSubgroups`: \(T^*\) contains a maximal
  split torus of \(D\)).
- `tM`, `inLevi`: \(T^*\) lies in \(M\), compatibly with \(D\to G\).
- `model`, `reductive`, `level`: a reductive integral model of \(D\) whose
  integral points are the preimage of \(K\) in \(D(F)\), that is,
  \(K_\eta\).
- `torusModel`, `torusReductive`, `torusIntegral`: a reductive integral
  model of \(T^*\), that is, a torus over the integers of \(F\), with a
  morphism of integral models to the model of \(D\) extending `t`.

The Borel subgroup \(B_{M_\eta,*}\) does not appear. In Waldspurger's
argument it only makes \(T^*\) a maximal torus of \(M_\eta\) lying in a
Borel subgroup defined over \(F\). In the quasi-split group \(M_\eta\) such
a torus is a maximally split maximal torus. Since \(M_\eta\) is a Levi
subgroup of an \(F\)-parabolic subgroup of \(G_\eta\), it contains a
maximal split torus of \(G_\eta\). So the field `maximal` keeps this
content, and no scheme for \(M_\eta\) is needed. The condition that the
hyperspecial point lies in the apartment of the split part of \(T^*\) is
expressed by asking that \(T^*\) extend to a torus in the reductive model
of \(D\): the fields `torusModel`, `torusReductive` and `torusIntegral`.

`CentralizerLevi C` is a Levi subgroup \(R\) of \(D\) with
\(T^*\subset R\subset M_\eta\), as on p. 142. It consists of the following.

- `R`, `parabolic`, `p`, `l`, `isParabolic`, `isLevi`: the Levi factor of
  a parabolic subgroup of \(D\) defined over \(F\).
- `tR`, `torus`: the factorization of \(T^*\to D\) through \(R\).
- `rM`, `inLevi`: a morphism \(R\to M\) compatible with \(D\to G\). This
  is the inclusion \(R\subset M_\eta\subset M\).
- `affine`: \(R\) is affine over \(F\). It is an instance, so that the
  rational points of \(R\) carry their topology.

## The statement

`CentralizerModelStatement` says that every `CentralizerPoint` has a
`CentralizerModel`. This is the good-position assertion of p. 142 above.
This file states it and does not prove it.
