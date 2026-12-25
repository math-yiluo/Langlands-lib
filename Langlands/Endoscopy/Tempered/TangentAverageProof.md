# Averaging the translates of a contracted coset

`Langlands.Endoscopy.Tempered.tangentAverage` proves
`TangentAverageStatement`: under its hypotheses the condition
`ShellAverages G p N A L ho hc` holds. The auxiliary lemmas named below
are private to the namespace
`Langlands.Endoscopy.Tempered.TangentAverage` of this module.

## Choice of the data

Fix \(z\in N\) with \(z\in A\) and \(z\notin pA\), and choose \(g\in G\)
from the hypothesis: \(p^{-1}gz\in A\), and every \(r\in L\) has an orbit
direction \(u\) at \(z\) with \(u-g^{-1}r\in L\). Since \(G\) is locally
compact, \(1\) has a compact neighborhood \(B\); the compact set required
by `ShellAverages` is \(K=B\cup\{g^{-1}\}\), and the translation level
for distributional invariance is \(L\) itself. The two uniform
statements below hold on a set of the product filter
\(\mathrm{atTop}\times\mathcal N(z)\) on pairs \((h,w)\). Such a set
contains a product \(D\times V\), where \(D\) contains all sufficiently
large \(h\) and \(V\) is a neighborhood of \(z\). This \(V\) is the required neighborhood,
and \(h\in D\) is the required threshold condition.

## Uniformity

`stabilizes`: by the tube lemma for \(\{1\}\times L\) inside the open set
\(\{(k,y): ky\in L\}\), elements sufficiently near \(1\) carry the compact
set \(L\) into the open set \(L\). Applying this also to their inverses
shows that for \(k\) near \(1\), \(ky\in L\) exactly when \(y\in L\).

`moves`: for \(r\in L\) take the sequence \(k_h\to1\) realizing a
direction \(u\) with \(u-g^{-1}r\in L\). Since \(L\) is open, eventually
\(k_h\) stabilizes \(L\), \(k_h^{-1}\in K\), and
\[
  p^{-(h+1)}(k_hw-w)-g^{-1}r\in L
\]
for \((h,w)\) in a set of the product filter. The same congruence holds
with \(r\) replaced by any \(s\) near \(r\) with
\(g^{-1}r-g^{-1}s\in L\). Compact induction on \(L\) then gives one set
of the product filter that serves every \(r\in L\) at once, with
\(k_h\) allowed to depend on \(r\). At \(w=p^{h+1}x\), since \(G\)
commutes with the scalars, the congruence reads
\(k_hx-x-g^{-1}r\in L\). As \(k_h\) acts additively and stabilizes
\(L\), it follows that \(k_h(x+L)=x+g^{-1}r+L\); this is `moved`, stated
for coset indicators pulled back along \(y\mapsto k_h^{-1}y\).

## The normalized finite coset average

`average`: let \(\pi:Y\to Y/L\) be the quotient map. It is locally
constant because \(L\) is open. Hence the image \(M=\pi(g^{-1}L)\) of the
compact subgroup \(L\) under the additive map \(y\mapsto\pi(g^{-1}y)\) is a
finite subgroup of \(Y/L\). Choose one representative \(r_q\in L\) for
each \(q\in M\), so \(\pi(g^{-1}r_q)=q\). Let \(b_q\) be the indicator of
the coset \(gx+r_q+gL\), that is, the indicator of \(x+g^{-1}r_q+L\)
pulled back along \(y\mapsto g^{-1}y\). Their sum at \(y\) is the
indicator of the condition \(\pi(g^{-1}y)-\pi(x)\in M\). Since
\(\pi(g^{-1}t)\in M\) for \(t\in L\), the sum is \(L\)-invariant. The
test is the normalized average
\[
  f=\frac1{|M|}\sum_{q\in M}b_q .
\]
Where \(f(y)\neq0\) there is \(t\in L\) with
\(g^{-1}y-(x+g^{-1}t)\in L\), so \(y=gx+t+gs\) with \(s\in L\).

Let \(T\) be invariant under the push-forwards along \(y\mapsto ky\),
\(k\in K\), on \(L\)-invariant tests. Invariance for \(g^{-1}\in K\) gives
\(T(b_q)=T(\mathbf 1_{x+g^{-1}r_q+L})\). By `moved`, this indicator is the
pullback of \(\mathbf 1_{x+L}\) along \(y\mapsto k^{-1}y\) for the element
\(k\) attached to \(r_q\). Invariance for \(k^{-1}\in K\) then gives
\(T(b_q)=T(\mathbf 1_{x+L})\). Both applications are to \(L\)-invariant
coset indicators. Averaging over the \(|M|\) summands gives
\(T(f)=T(\mathbf 1_{x+L})\).

## Support

`support`: the tube lemma at \((0,z)\in F\times Y\) with compact parameter
set \(L\times L\) puts \(p^{-1}gw+t(r+gs)\) in the open set \(A\) for all
\(r,s\in L\), uniformly for \((t,w)\) near \((0,z)\). Since \(p^h\to0\),
taking \(t=p^h\) gives a set of the product filter. At \(w=p^{h+1}x\)
one has \(p^{-1}gw=p^hgx\), so every \(y=gx+r+gs\) with \(f(y)\neq0\)
satisfies \(p^hy\in A\), the support condition of `ShellAverages`.
