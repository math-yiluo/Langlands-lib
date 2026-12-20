# Products over root inversion sets for a composite

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§A.6 "Proof of Proposition 1.7.2", Lemma A.6.2, p. 152. The lemma is used twice in the proof of
Lemma A.6.1: once for the epsilon factors \(f(\beta_1)=\epsilon(1/2,\pi_\lambda,\rho_{\beta_1},\psi_F)\)
on the roots of \(A_{\widehat{M_1^\circ}}\) in \(\widehat{G^\circ}\), and once for
the Langlands constants \(f_1,f_2\) on the reduced relative roots that make up
\(\lambda(w)\).

## The paper's statement

Let \(V\) be a finite-dimensional real vector space. For \(i=1,2,3\) let
\(P_i\subset V\) be finite with \(R_i=P_i\cup -P_i\) a disjoint union; for
\(\beta_i\in R_i\) write \(\beta_i>0\) if \(\beta_i\in P_i\) and \(\beta_i<0\) if
\(-\beta_i\in P_i\). Let \(w_1,w_2\) be automorphisms of \(V\) with
\(w_1(R_1)=R_2\) and \(w_2(R_2)=R_3\). For \(f\colon R_1\to\mathbb C^\times\),
\[
\prod_{\substack{\beta_1>0\\ w_1\beta_1<0}} f(\beta_1)\cdot
\prod_{\substack{w_1\beta_1>0\\ w_2w_1\beta_1<0}} f(\beta_1)\cdot
\prod_{\substack{\beta_1>0\\ w_2w_1\beta_1<0}} f(\beta_1)^{-1}
=\prod_{\substack{\beta_1>0\\ w_1\beta_1<0,\ w_2w_1\beta_1>0}} f(\beta_1)f(-\beta_1),
\]
all products over \(\beta_1\in R_1\).

## The Lean statement

`RootInversionProductStatement V M` states exactly this identity, with the
following harmless generalizations, each of which contains the paper's case.

- \(V\) is any additive commutative group with decidable equality (a real
  vector space is one).
- \(w_1,w_2\) are additive maps `V →+ V` (linear automorphisms are additive),
  and only the inclusions \(w_1(R_1)\subseteq R_2\), \(w_2(R_2)\subseteq R_3\)
  are assumed (they follow from the paper's equalities).
- \(f\) is a function from \(V\) to any commutative group \(M\); only its
  values on \(R_1\) enter, so a function \(R_1\to\mathbb C^\times\) is the case
  \(M=\mathbb C^\times\) after extension by \(1\) off \(R_1\).

The hypothesis `Disjoint P (-P)` (pointwise negation of a finite set) is the
disjointness of \(R=P\cup -P\). The conditions \(\beta>0\) and \(\beta<0\) are
written `β ∈ P` and `-β ∈ P`, as in the paper; every product is a
`Finset.filter` of `P₁ ∪ -P₁`.

The file states the identity and does not prove it.
