# Recovering scaled degree masses from their values in large degrees

`Langlands.Ngo.Counting.scaledDegreeComparison` proves
[`ScaledDegreeComparisonStatement`](ScaledDegreeComparison.md). For the two
scheme actions with represented finite type lattice quotients, `mass_congr`
from [the lattice comparison proof](LatticeComparisonProof.md) supplies
finiteness of both twist groupoids in every positive degree. These witnesses
work for all coefficient fields, characters and bases in the statement.

Write \(M_i,M'_i\) for the two [normalized masses](DegreeTwists.md) with
Frobenius-invariant finite-order characters over a field \(K\) of
characteristic zero. Suppose \(b^i M_i=(b')^i M'_i\) for positive \(i\ge N\).
If this equality fails at some \(n>0\), `Module.Projective.exists_dual_eq_one`
gives a rational linear functional \(\varphi:K\to\mathbb Q\) such that
\[
 \varphi(b^n M_n)-\varphi((b')^n M'_n)=1.
\]

## The extra denominator

Set \(A=\varphi(M_n)=u/v\) in lowest terms, with \(v>0\). By `mass_congr`
there are positive integers \(d,m\) such that for every prime
\(p\equiv 1\pmod m\), writing \(C=\varphi(M_{np})\), we have
\(d(C-A)=pz\) for some integer \(z\). Fix \(D=dv\) before choosing \(p\).

The lemma `scaled_congr` applies `ZMod.pow_card` to \(b^n\) modulo \(p\),
so \(b^{np}-b^n=pt\) for an integer \(t\). Multiplication by a natural
power commutes with \(\varphi\) by `map_nsmul`. Thus
\[
\begin{aligned}
 D\bigl(\varphi(b^{np}M_{np})-\varphi(b^n M_n)\bigr)
 &= v b^{np}d(C-A)+d(vA)(b^{np}-b^n) \\
 &= p\bigl(v b^{np}z+dut\bigr).
\end{aligned}
\]
The extra factor \(v\) makes the second term an integral multiple of \(p\).
The argument allows \(b=0\). The second action and base \(b'\) give their
own positive denominator \(E\) and modulus \(r\).

## One prime for both actions

Use `Nat.exists_prime_gt_modEq_one` to choose \(p>\max(N,DE)\) with
\(p\equiv1\pmod{mr}\). Both congruences apply. Since \(np\ge p>N\), the
scaled masses in degree \(np\) have the same image under \(\varphi\).
Multiplying the second congruence by \(D\) and subtracting the first
multiplied by \(E\) gives \(p\mid DE\) by `prime_dvd`, because the images
at degree \(n\) differ by one. This contradicts \(0<DE<p\).

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 8.1.14
(pp. 140–141), gives the unscaled comparison over the base field. The
factor \(q^{rn}\) in §8.6.8 (p. 163) corresponds to \(b=1\), \(b'=q^r\)
for natural \(r\). Here the conclusion holds in every positive degree and
both bases are arbitrary natural numbers.
