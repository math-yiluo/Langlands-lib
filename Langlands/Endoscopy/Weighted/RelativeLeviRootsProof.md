# Completeness of the real description of relative Levi root sets

The theorem `relativeLeviRoots` proves `RelativeLeviRootsStatement` from the module `Langlands.Endoscopy.Weighted.RelativeLeviRoots`. That statement describes the root sets of centralizers of fixed-centre subtori from J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 161–162, (5)–(7) (`waldspurger-2009-twisted-weighted-fl`). The proof uses only linear algebra over $\mathbb R$ together with three duality results for the complex dual torus from the modules `RealDualTorusProof` and `DualNeutralAnnihilatorProof`:

* `mem_torusDirections_latticeAnnihilator`: a real direction $v$ belongs to `torusDirections` of the annihilator of a lattice $A$ exactly when $v$ vanishes on $A$. The proof composes $v$ with the real exponential.
* `vanishingLattice_torusDirections`: the integral characters vanishing on those directions form the saturation of $A$.
* `dualNeutral_latticeAnnihilator`: the identity component of the annihilator of $A$ is the annihilator of the saturation of $A$.

Notation: $a:E\to\operatorname{Hom}(Y_D,\mathbb R)$ is linear, $b_i\in Y_D$ for $i\in I$, $R\subseteq E$ is a subspace, and $\Phi(U)=\{i\mid a(x)(b_i)=0\ \forall x\in U\}$ is `zeroRoots`. The map $a$ need not be injective, and $E$ need not be finite-dimensional.

## Finiteness, recovery and injectivity

`RelativeLeviRoots` is a subtype of `Set I`, and $I$ is finite, so it is finite (`Subtype.finite`).

Let $J=\Phi(U)$ with $U\le R$, and let $V$ be its space, the set of $x\in R$ with $a(x)(b_i)=0$ for all $i\in J$. Clearly $V\le R$ and $J\subseteq \Phi(V)$. Every $x\in U$ lies in $R$ and is killed by the equations of $J$, so $U\le V$. Since $\Phi$ reverses inclusions, $\Phi(V)\subseteq \Phi(U)=J$. This is the private lemma `space_roots`. It gives the third clause and also injectivity of the space map: equal spaces have equal root sets $\Phi(V)$. The fourth clause holds because `centralizer` uses $U\cap R$, which equals $U$ when $U\le R$.

## From a subspace to a subtorus

Let $Z=\operatorname{Ann}(A)$, where $A\le Y_D$, and suppose $a(R)$ is the space of directions of $Z$. Given $U\le R$, put $W=a(U)$, let $\Lambda$ be the vanishing lattice of $W$, and take $S=\operatorname{Ann}(\Lambda)$. This is `realSubtorus D W`. The private lemma `isSubtorusCentralizer_zeroRoots` checks the four conditions of `IsSubtorusCentralizer`.

* $S\le Z$: every $v\in W$ lies in $a(R)$, the directions of $Z$, so $v$ vanishes on $A$ by `mem_torusDirections_latticeAnnihilator`. Hence $A\le\Lambda$ and $\operatorname{Ann}(\Lambda)\le\operatorname{Ann}(A)$.
* $S$ is defined by the character equations $\Lambda$.
* $S$ is connected: $\Lambda$ is saturated, because $v(ny)=nv(y)$ in $\mathbb R$. So `dualNeutral_latticeAnnihilator` gives $S^\circ=\operatorname{Ann}(\Lambda)=S$.
* The root sets agree. If $i\in \Phi(U)$, then $b_i\in\Lambda$, so every $t\in S$ is trivial on $b_i$. Conversely, suppose every $t\in S$ is trivial on $b_i$, and let $x\in U$. Then $a(x)$ vanishes on $\Lambda$, so $a(x)$ is a direction of $S$ by `mem_torusDirections_latticeAnnihilator`. By the definition of `torusDirections`, $a(x)(b_i)=0$.

## From a subtorus to a subspace

Let $S=\operatorname{Ann}(B)\le Z$ with $S^\circ=S$, and let $J$ be the set of $i$ such that every $t\in S$ is trivial on $b_i$. Let $T$ be the directions of $S$ and put $U=R\cap a^{-1}(T)$. The private lemma `exists_roots_of_isSubtorusCentralizer` shows $\Phi(U)=J$.

* If $i\in J$ and $x\in U$, then $a(x)\in T$, so $a(x)(b_i)=0$ by the definition of `torusDirections`.
* Let $i\in \Phi(U)$. Every $v\in T$ is a direction of $Z$, because `torusDirections` is monotone and $S\le Z$. Since $a(R)$ is the space of directions of $Z$, we can write $v=a(x)$ with $x\in R$, and then $x\in U$. Hence $v(b_i)=0$. Thus $b_i$ lies in the vanishing lattice of $T$, which is the saturation of $B$ by `vanishingLattice_torusDirections`. By `dualNeutral_latticeAnnihilator`, $S=S^\circ$ is the annihilator of that saturation, so every $t\in S$ is trivial on $b_i$.
