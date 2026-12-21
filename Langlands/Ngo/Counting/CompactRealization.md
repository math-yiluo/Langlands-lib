# Compact supports for the finite type quotient formulas

`Langlands.Ngo.Counting.CompactRealizationStatement` asks for a single
`CompactExtension` $E$ and finite étale pullbacks $T$ on its groups. This
is the common existence assertion behind the hypotheses of [the character
trace formula](FiniteTypeTrace.md), [the lattice formula](FiniteTypeLattice.md),
[the coarse scheme formula](FiniteTypeDM.md) and [the comparison under
refinement](FiniteTypeTransfer.md). The assertion is derived from those
interfaces. It neither constructs the groups nor characterizes the extension
uniquely.

## Grading and operators

Let $k$ be a finite field of order $q$ and let $\ell$ be a prime invertible
in $k$. Primality of the characteristic and its inequality to $\ell$ are
explicit for both $k$ and $\bar k$ in the statement. For **every**
quasi-compact locally finite type $X\to\operatorname{Spec} k$, $E$ gives a
bounded family of finite dimensional `PadicAlgCl ℓ` vector spaces in
`ModuleCat.{u+1}` for $k$ in `Type u`. There are contravariant pullbacks
by all geometric automorphisms and a bijective $F_X$. Write $B$ for
extension of scalars to $\bar k$ and $\Phi_X$ for the base change of the
model's $q$-power Frobenius. If $e\circ\Phi_X=\Phi_X\circ d$, then
$F_Xe^*=d^*F_X$.

For separated $X$ with $a:BX\to\operatorname{Spec}\bar k$ the comparison
`E.AgreesOnSeparated` in degree $i\in\mathbb Z$ is a linear equivalence to
[the geometric compact group](GeometricCompact.md)
$$
 \operatorname{Hom}(\mathbf 1[-i],Ra_!\mathbf 1).
$$
There is no Tate twist. The equivalence takes $e^*$ to `compactMap` for
$e$ and $F_X$ to `compactFrobenius`, the pullback by $\Phi_X$. This is
[geometric Frobenius](CompactFrobeniusProof.md) on compact cohomology,
although $\Phi_X$ induces arithmetic Frobenius on geometric points.

`E.HasLocalization` supplies the long exact sequence from a separated
open $U$ to $X$ to its reduced closed complement $Z$ and back to $U$ in
the next degree. Frobenius and compatible geometric automorphisms commute
with all maps, including the boundary. For a finite étale surjection
$r:Y\to X$, $T$ gives $r^*$ commuting with Frobenius and with geometric
automorphisms over one another. `T.AgreesOnSeparated` compares this map
on separated schemes with `geometricCompactMap` for $r$, preserving the
upstairs automorphisms. `T.HasLocalization` supplies compatible rows for
such a decomposition and its inverse image, with equivariance upstairs.
The comparisons and rows are existential in each predicate. The groups
and operators are shared. No restriction on the degree prime to $\ell$
is imposed.

## Application and scope

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.1–6,
8.1.9–14, pp. 136–141 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
the finite type scheme in Proposition 8.1.6 need not be separated.
Proposition 8.1.13 uses finite type lattice quotients and compares the
character spaces under refinement. The application over degree $n>0$
uses the same operators for every $n$. For a finite type commutative
group $P$ acting on $X$, the normalization of `finiteTypeTrace` is
$$
 |P^0(\mathbf F_{q^n})|\sum_{[z]}\frac{\chi(p_z)}{|\operatorname{Aut}(z)|}
 =\sum_i(-1)^i\operatorname{Tr}(F_X^n\mid E^i(X)_\chi),
$$
where $\chi$ comes from a Frobenius-invariant component character and
$z=(x,p_z)$ has $p_z\sigma^n(x)=x$ for geometric Frobenius $\sigma$.
The lattice application requires represented finite type quotients and
the stabilizer, lattice and character hypotheses of `FiniteTypeLatticeStatement`.
For a Deligne–Mumford stack the application in `FiniteTypeDMStatement`
requires a quasi-compact diagonal, a coarse scheme and compatible geometric
action. It retains the inner arrows in the automorphism denominators and
uses cohomology on the coarse scheme or its lattice quotient. It gives no
identification with cohomology defined on a stack.

Laumon–Ngô, *Le lemme fondamental pour les groupes unitaires*, Appendix
A.3, pp. 569–571 (`laumon-ngo-2008-unitary-published`, SHA-256
`b14685da6398b182796dfe6174ff2267e52a8ee3743a380dbc35fabcf546268f`),
assumes a proper scheme, a smooth group and split component group. Its
fixed point calculation motivates the normalization. The extension and
localization asserted here go beyond that setting.
