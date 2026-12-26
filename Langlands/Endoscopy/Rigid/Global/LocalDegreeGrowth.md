# Growth of local degrees at a finite place

Module `Langlands.Endoscopy.Rigid.Global.LocalDegreeGrowth`.

This module proves that inside an open normal subgroup $V$ of the absolute Galois group
$\Gamma_v = \mathrm{Gal}(\bar F_v/F_v)$ of the completion of a number field $K$ at a finite place
$v$ one finds open subgroups $W \le V$ whose index $[V : W]$ is divisible by any given positive
integer. It is an internal, standard fact of local class field theory made explicit with
unramified roots of unity; it feeds
[GlobalDegreeGrowth](GlobalDegreeGrowth.md). The namespace is
`Langlands.Endoscopy.Rigid.Global`.

## Declarations

- `pow_sub_one_dvd_pow_sub_one_iff hQ hN`: for natural numbers $Q \ge 2$ and $N > 0$,
  $Q^N - 1 \mid Q^k - 1$ if and only if $N \mid k$.
- `geometricFrobenius_inv_apply_of_pow_eq_one hg hm hm0 hx`: let $g$ be a geometric Frobenius
  lift (`IsGeometricFrobeniusLift`), $m \neq 0$ an integer that is a unit in the valuation ring
  of $\bar F_v$, and $x$ an $m$-th root of unity. Then $g^{-1}(x) = x^q$, where $q$ is the
  residue cardinality of $v$.
- `exists_isOpen_le_dvd_relIndex V hV hN`: for an open normal subgroup $V$ of $\Gamma_v$ and
  $N > 0$ there is an open subgroup $W \le V$ with $N \mid [V : W]$ (`Subgroup.relIndex`).

The private lemmas say that $q$ vanishes in the residue field of $\bar F_v$, that $q > 1$,
that roots of unity are integral, and that $q^n - 1$ is a unit in the valuation ring for
$n \ne 0$.

## Proofs

**The arithmetic lemma.** The implication from $N \mid k$ is Mathlib's
`Nat.pow_sub_one_dvd_pow_sub_one`. Conversely write $k = Nt + s$ with $0 \le s < N$. Then
$Q^k - 1 = Q^s(Q^{Nt} - 1) + (Q^s - 1)$ and $Q^N - 1 \mid Q^{Nt} - 1$, so
$Q^N - 1 \mid Q^s - 1$. As $0 \le Q^s - 1 < Q^N - 1$, this forces $Q^s = 1$, so $s = 0$.

**Frobenius on roots of unity.** The root of unity $x$ lies in the valuation ring. The inverse
$g^{-1}$ acts on the residue field as $y \mapsto y^q$, so $g^{-1}(x)$ and $x^q$ are $m$-th roots
of unity with the same residue. Reduction is injective on $m$-th roots of unity when $m$ is a
unit (`LocalGalois.Separable.eq_of_pow_eq_one_of_sub_mem`), so $g^{-1}(x) = x^q$.

**Degree growth.** Let $g$ be the chosen geometric Frobenius lift and $d = [\Gamma_v : V]$.
Then $g^{-d} \in V$. Put $m = q^{dN} - 1$, a unit in the valuation ring, and choose a
primitive $m$-th root of unity $\zeta$. The stabilizer of $\zeta$ is open and normal, since
every $m$-th root of unity is a power of $\zeta$. Let $W = V \cap \mathrm{Stab}(\zeta)$. By
the previous lemma $g^{-dk}(\zeta) = \zeta^{q^{dk}}$, which equals $\zeta$ exactly when
$m \mid q^{dk} - 1$, that is, when $N \mid k$ by the arithmetic lemma (with $Q = q^d$). So the
class of $g^{-d}$ in $V/W$ has order exactly $N$, and $N$ divides $|V/W| = [V : W]$.
