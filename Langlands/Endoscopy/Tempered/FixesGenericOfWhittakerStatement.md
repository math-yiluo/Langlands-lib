# A preserved Whittaker functional fixes the generic summand

`Langlands.Endoscopy.Tempered.FixesGenericOfWhittakerStatement` is the
linear-algebra step that derives the hypothesis
`Langlands.Endoscopy.Tempered.FixesGeneric` from a Whittaker functional
preserved by the operator.

## Setting

Let $G$ be a group with a topology, $U\subseteq G$ a subgroup and
$\chi:U\to\mathbb C^\times$ a character. For a complex representation $V$ of
$G$ write $W(V)$ for `Whittaker.functionals U χ V`, the space of linear
functionals with $\ell(uv)=\chi(u)\ell(v)$ for $u\in U$.

Let $(R_b)_{b\in J}$ be a family of complex representations, with
equivariant endomorphisms $T_b$ of $R_b$. Let $D_b$ be a `Splitting` of $R_b$:
a finite direct sum decomposition into admissible irreducible summands
$V_{bi}$ with equivariant inclusions $e_{bi}$ and projections $p_{bi}$. The
index set $J$ is arbitrary and may be infinite. An occurrence $a=(b,i)$ is
`Generic` when $W(V_{bi})$ is nontrivial.

## Statement

Assume, for every $b$ with $W(R_b)\neq 0$:

1. $\dim W(R_b)=1$;
2. there is a nonzero $\Omega_b\in W(R_b)$ with $\Omega_b\circ T_b=\Omega_b$.

Then `FixesGeneric T D U χ` holds: $T_b e_{bi}=e_{bi}$ for every generic
occurrence $(b,i)$.

When $W(R_b)=0$ no summand of $R_b$ is generic, so nothing is required for
that $b$. The statement does not assume that equivalent summands are absent.

## Origin

In Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`), §D.2 pp. 181–182, the operator
$\langle u,\tilde\pi_{M,\mathfrak w}\rangle R_P(w_u,\tilde\pi_{M,\mathfrak w},\phi_M)$
on $I_P(\pi_{M,\mathfrak w})$ preserves the unique generic constituent
$\pi_{\mathfrak w}$. It is assumed to act on it by $1$, and the paper notes that
for classical groups this follows from Theorem 1.8.1(1) and Lemma 6.3.1.

This statement is the part of that deduction that uses only linear algebra
and irreducibility. In the application, $R_b=I_P(\pi_{M,b})$ and $T_b$ is the
paired operator. Dimension one of $W(R_b)$ is the uniqueness of Whittaker
functionals combined with heredity (Rodier). $\Omega_b$ is the Jacquet
functional $\Omega(\pi_{M,b})$. Its preservation by $T_b$ combines
Theorem 1.8.1(1) with the compatibility of the paired extension with the
Levi Whittaker functional. Neither input is assumed or concluded here.
