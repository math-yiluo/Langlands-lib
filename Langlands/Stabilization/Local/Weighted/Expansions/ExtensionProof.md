# Proof of the change of fibre formulas

`extensionTransport` proves `ExtensionStatement` in its full universe
generality (parameters `u v w x y z`). It is the conjunction of
`rhoTransport`, which proves `RhoTransportStatement`, and `sigmaTransport`,
which proves `SigmaTransportStatement`. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

**Source.** C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), source ID
`moeglin-waldspurger-2016-twisted-stabilization-1`, II.3.6 « Quelques
formalités », printed pp. 286–289. The ordinary square is the commutative
diagram on p. 286 that defines $\rho^{\tilde G^\natural}_{J,\lambda^\natural}$.
The recursive square is the descent of $\sigma^{\tilde G^\natural}_J$ to
$\sigma^{\tilde G^\natural}_{J,\lambda^\natural}$ on p. 287. MW justify
these points by checking the definitions or by calculations « analogues à
ceux de la preuve de 1.10 ». The theorem proves the linear part of these
checks for given fibre maps satisfying its hypotheses. The same linear
pattern recurs in the identification of the $\natural$ and $\flat$ data on
p. 287 and in the remark on pp. 288–289 that an identification of the
$\rho_J$ « se propage formellement » to the $\sigma_J$. $\rho_J$ is the coefficient
`rationalRhoJ` of II.3.4. $\sigma_J$ is the recursion `sigmaJ` of
II.3.5(1), pp. 285–286.

**Normalization.** It is the one of `Extension`. Haar measures are fixed.
A Haar measure on the central torus $C^\natural(F)$ identifies
$\mathrm{Mes}(M^\natural(F))$ with $\mathrm{Mes}(M(F))$, as on p. 286.
Each measure line is then $\mathbb C$, and the factors that come from the
measure on $C^\natural(F)$ belong to the fibre map $L$. The germ space
$U_{\natural,J}$ consists of the $u\circ q$ with $u\in U_J$ (p. 286), and
the roots correspond through $\alpha\mapsto\alpha\circ q$. Both sides
therefore use the same space `rationalU F N S n J`, with the same
numerator set $S$, denominator $N$, rank $n$, lattice $J$ and
residue-normalized absolute value as in `RationalSpace`. The coefficient
$i_{\tilde M}(\tilde G,\tilde G'(s))$ of II.3.5(1) is the scalar used in
`sigmaJ`: `endoscopicFactor` with Levi index $1$ and the ambient
`matrixCenterIndex`, entering with a minus sign. The same scalar appears on
both sides. The proof uses these choices only through the definitions. It
holds for every natural $N$, every $S$, $n$ and $J$, all weights $b,c$
and every field $F$ allowed by the statement.

## Three linear lemmas

The file proves three private lemmas about complex vector spaces.

* `unique_descent`: if $L$ is surjective and $f=g\circ L$, then $g$ is
  the only map with this property. Two such maps agree on $L(x)$ for
  every $x$, and every vector has this form.
* `agree_on_support`: if two linear maps agree on every basis vector
  $B_k$ with $B.\mathrm{repr}(x)_k\ne0$, they agree on $x$. Expand $x$
  as $\sum_k B.\mathrm{repr}(x)_k\,B_k$ (`Module.Basis.linearCombination_repr`)
  and compare the sums term by term.
* `change_then_project`: let $K'\subseteq K$ and $J'\subseteq J$ be
  subspaces with $L(K)\subseteq J$ and $L(K')\subseteq J'$, and let $u$
  be linear. Then
  $(1\otimes\bar L_{K,J})\circ(u\otimes\pi_{K',K})
   =(u\otimes\pi_{J',J})\circ(1\otimes\bar L_{K',J'})$
  on $U\otimes(D/K')$. Both sides are additive, so it suffices to take
  a simple tensor $v\otimes[\delta]$. Both sides then give
  $u(v)\otimes[L\delta]$ by definition.

## The ordinary square (`rhoTransport`)

*Kernel inclusion.* Let $f$ be a target test. The hypothesis gives a
source test $g$ with $(LD_j)(tf)=D_j(rg)$ for every $j$. So the two
functionals $\delta\mapsto(L\delta)(tf)$ and $\delta\mapsto\delta(rg)$
agree on the basis $D$, and `Module.Basis.ext` shows they are equal. If
$\delta$ lies in `orbitalAnn p r`, then $\delta(rg)=0$, hence
$(L\delta)(tf)=0$. Since $f$ is arbitrary, $L\delta$ lies in
`orbitalAnn q t`. This gives the witness `h` and the map
$\bar L$ = `mapQ` on the induction quotients. Put
$P=1\otimes\bar L$.

*The identity $P\rho_{J,p}=\rho_{J,q}L$.* By `Module.Basis.ext` it
suffices to check it on each $D_j$. By `Module.Basis.constr_basis` the
left side is $v\otimes[LD_j]$, where $v$ is the germ of
`rationalClassSum F N S n J (b j)`. Compare the maps
$x\mapsto v\otimes[x]$ and $\rho_{J,q}$ at $x=LD_j$ by
`agree_on_support` in the basis $H$. Let $k$ be an index with
$H.\mathrm{repr}(LD_j)_k\ne0$. The hypothesis on weights gives
$b_j(R)=c_k(R)$ for every $R$ in `basesIn S n J`. So the two class sums
are equal term by term (`Finset.sum_congr`), and $v$ is the germ of the
class sum with weights $c_k$. Then both maps send $H_k$ to
$v\otimes[H_k]$, the second by `constr_basis`.

*Uniqueness.* If $L$ is surjective, `unique_descent` shows that
$\rho_{J,q}$ is the only map $\rho$ with $P\rho_{J,p}=\rho L$.

## The recursive square (`sigmaTransport`)

`rhoTransport` gives the kernel inclusion `h`, the same $P$ and the
identity $P\rho_{J,p}=\rho_{J,q}L$. Apply both sides of the claimed
identity $P\sigma_J=\Phi l$ to a stable distribution $\delta$ and unfold
`sigmaJ`. Both sides are a sum of an ordinary term and the sum over
contributing indices, and the two parts are compared separately.

* *Ordinary term.* The left side is $P\rho_{J,p}(\mathrm{forget}\,\delta)$.
  The first square makes it $\rho_{J,q}(L\,\mathrm{forget}\,\delta)$. The
  hypothesis $L\circ\mathrm{forget}_p=\mathrm{forget}_q\circ l$ makes it
  $\rho_{J,q}(\mathrm{forget}\,l\delta)$.
* *Smaller terms.* For each contributing $i$ the scalar is the same on both
  sides, so compare
  $P(\iota_i\otimes\pi_{p,i})\sigma_i(\delta)$ with
  $(\iota_i\otimes\pi_{q,i})\tau_i(l\delta)$. Here $\iota_i$ includes
  the germ spaces and $\pi_{p,i}$, $\pi_{q,i}$ project the smaller
  induction quotients to the ambient ones. `change_then_project`, with the
  kernel inclusions `ha i`, `ha' i` and the preservation `hL i`, moves
  $P$ inside:
  $P(\iota_i\otimes\pi_{p,i})=(\iota_i\otimes\pi_{q,i})(1\otimes\bar L_i)$.
  The hypothesis $(1\otimes\bar L_i)\sigma_i=\tau_i l$ then gives the
  right side.

So the two sides agree on every $\delta$. Since $l$ is surjective,
`unique_descent` shows that $\Phi$ is the only map $\varphi$ with
$P\sigma_J=\varphi l$.

The theorem assumes the fibre maps, their compatibility on tests and on
stable distributions, the agreement of class weights and the inclusions of
germ spaces and kernels. It does not construct these maps for a given
central extension or change of auxiliary data.
