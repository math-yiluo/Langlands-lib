# The local Picard group and its action on lattices

`Langlands.Ngo.LinearSpringer.springerPicard` proves
[`SpringerPicardStatement`](SpringerPicardStatement.md). Write $O=K[[t]]$,
$F=K((t))$ and let $\gamma\in M_n(O)$ have regular reduction and characteristic
polynomial $P$. Set $B=O[x]/(P)$ and $E=F[x]/(P)$. Fix any $F$-linear
isomorphism $\varphi:F^n\to E$ intertwining $\gamma$ and multiplication by $x$.
The proof identifies the centralizer of $\gamma$ in $\mathrm{GL}_n(F)$ with
$E^\times$, its subgroup in $\mathrm{GL}_n(O)$ with $B^\times$, and the action
on transported lattices with multiplication in $E$.

The resulting bijection $\mathrm{localPicard}(\gamma)\simeq E^\times/B^\times$
is the description on points in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), §3.6.1, p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

## Computing the centralizer

For $a\in E$, `mulMatrix φ a` represents the map
$v\mapsto\varphi^{-1}(a\varphi(v))$. Write this matrix as $M_a$. Evaluating
on vectors proves $M_aM_b=M_{ab}$ and $M_1=1$. Evaluating at $\varphi^{-1}(1)$
recovers $a$ and proves injectivity. Since $M_x=\gamma$ and $E$ is commutative,
all $M_a$ commute with $\gamma$.

Conversely, suppose $C$ commutes with $\gamma$. The transported linear map
$T=\varphi C\varphi^{-1}$ commutes with multiplication by $x$, hence by induction
with multiplication by every polynomial in $x$ over $F$. Every element of $E$
has such a representative, so $T(zy)=zT(y)$. Taking $y=1$ gives $C=M_{T(1)}$
(`eq_mulMatrix_of_commute`).

A unit $e$ maps to $M_e$ with inverse $M_{e^{-1}}$ in `unitsHom`. For any
centralizer element $c$, write $c=M_a$ and $c^{-1}=M_{a'}$ by the preceding
argument. Injectivity implies $aa'=1$, so $a$ defines a unit mapping to $c$.
This proves bijectivity and yields the group isomorphism $\Psi$ in `unitsEquiv`.

## The action and the integral subgroup

Writing vectors in $gO^n$ as $gw$ and using $\varphi(M_e v)=e\varphi(v)$ gives
$$
 \varphi(\Psi(e)gO^n)=e\varphi(gO^n)
$$
in `transportLattice_unitsEquiv_mul`. To apply this equality to the standard
lattice, note that $1$ represents a regular point by the hypothesis on $\gamma$.
Thus `regular_iff_orderMultiple` from [the lattice proof](SpringerLatticeProof.md)
gives $\varphi(O^n)=Be_0$ for some $e_0\in E^\times$.

The map $B\to E$ is injective by `orderMap_injective`. Indeed, divisibility by
the monic polynomial $P$ reflects back from $F[x]$ to $O[x]$ by
`Polynomial.map_dvd_map`. If $Be_0=eBe_0$, then $ee_0=be_0$ and
$e_0=eb'e_0$ for some $b,b'\in B$. Cancelling $e_0$ and using injectivity
gives $bb'=1$ in $B$, so $e$ comes from a unit of $B$. Conversely such a unit
and its inverse preserve $Be_0$. This proves `orderMultiple_eq_mulSubmodule_iff`.

Membership in `integralGL K n` requires both the matrix and its inverse to be
integral. By `latticeOf_eq_iff` and `QuotientGroup.eq` this amounts to equality
$\Psi(e)O^n=O^n$. Transporting by $\varphi$ reduces the equality to the stabilizer
calculation above, proving `mem_integralGL_iff`.

## Passing to cosets

Two centralizer elements $a,b$ represent the same coset precisely when
$a^{-1}b\in\mathrm{GL}_n(O)$. By `mem_integralGL_iff`, this holds exactly when
$\Psi^{-1}(a)^{-1}\Psi^{-1}(b)$ lies in the image of $B^\times$. Thus
`Quotient.congr` applied to $\Psi^{-1}$ gives the equivalence of sets
`picardEquiv`. The formula $[\Psi(e)]\mapsto[e]$ follows by cancellation in
`picardEquiv_mk`.
