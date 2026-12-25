# Proof of positive rescaling

The theorem `Langlands.Endoscopy.Tempered.positivePairing` proves
[`PositivePairingStatement`](PositivePairingStatement.md) in all seven of
its universes. The argument is linear algebra: rescaling by a nonzero
scalar, and the finite order of one paired operator. No input from the
representation theory of \(M\) is used.

## The rescaled data

Let \(c=ut/s\), a positive real number because \(s,t,u>0\). The proof
chooses

- \(B_a\), the extension `Extension θ (ρ a)` (an intertwining equivalence
  `A (π g x) = π (θ g) (A x)`) whose linear equivalence is that of \(A_a\)
  followed by multiplication by the unit \(c^{-1}\). The intertwining
  relation for \(B_a\) is that of \(A_a\) multiplied by \(c^{-1}\), and
  \(B_a=c^{-1}A_a\) as linear maps;
- \(F'_\xi=c^{-1}F_\xi\);
- \(v=c^{-1}u\).

Then \(vt=c^{-1}ut=s\), because \(cs=ut\). If \(F_\xi(f)=uz\), then
\(F'_\xi(f)=c^{-1}uz=vz\).

## The rescaled character identity

Suppose that \(F'_\xi(f)=D_\xi(g)\) for every \(\xi\). Since \(D_\xi\) is
linear,
\[
F_\xi(f)=c\,F'_\xi(f)=c\,D_\xi(g)=D_\xi(cg),
\]
so \(f\) and \(cg\) match for the original distributions, and the
hypothesis gives \(\sum_a \Theta_{A_a}(f)=T(cg)=c\,T(g)\), where
\(\Theta_{A}\) denotes `twistedDistribution μ (ρ a) (hρ a) A`. The twisted
distribution is linear in the operator
(`BaseChange.twistedDistribution_smul`), so
\[
\sum_a \Theta_{B_a}(f)=c^{-1}\sum_a \Theta_{A_a}(f)=c^{-1}c\,T(g)=T(g).
\]

## Rigidity from one finite paired occurrence

Fix \(a\) with a `FinitePairedAction` of \(A_a\): \(A_a=\lambda(w)R(w)\)
with \(R\) a representation of a group \(W\), \(\lambda:W\to\mathbb C^\times\)
a character and \(w\in W\) of finite order.

The private lemma `pairedOrder` takes \(n>0\) with \(w^n=1\). The scalar
\(\lambda(w)\) commutes with \(R(w)\), and \(\lambda\) and \(R\) preserve
powers, so
\[
A_a^n=\lambda(w)^nR(w)^n=\lambda(w^n)R(w^n)=1 .
\]

Let \(i:X\to V_a\) be injective with \(i(Cz)=B_a(i z)\), and let \(\omega\)
be a nonzero functional with \(\omega(Cz)=\omega(z)\). Since
\(B_a=c^{-1}A_a\), this gives \(A_a(iz)=c\,i(Cz)\). The private lemma
`fixedRescaling` concludes \(c=1\):

1. Induction on \(l\) gives \(A_a^l(iz)=c^l\,i(C^lz)\). For \(l=n\) the
   left side is \(iz\), and injectivity of \(i\) gives \(z=c^nC^nz\).
2. Induction on \(l\) gives \(\omega(C^lz)=\omega(z)\).
3. Choose \(z\) with \(\omega(z)\neq0\). Applying \(\omega\) to
   \(z=c^nC^nz\) gives \(\omega(z)=c^n\omega(z)\), hence \(c^n=1\) in
   \(\mathbb C\), and so in \(\mathbb R\).
4. The map \(x\mapsto x^n\) is injective on nonnegative reals for
   \(n\neq0\) (`pow_left_inj₀`), so \(c=1\).

With \(c=1\): the equation \(vt=s\) becomes \(ut=s\); every \(B_b\)
equals \(c^{-1}A_b=A_b\) as a linear map, for every index \(b\), not only
the chosen \(a\); and \(F'=c^{-1}F=F\).

## Source

The statement and its role follow Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, as described in
[`PositivePairingStatement`](PositivePairingStatement.md). The argument
above is internal and uses no further input from that source.
