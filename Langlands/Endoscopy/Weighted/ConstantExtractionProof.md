# Extracting the constant from a logarithmic expansion

`Langlands.Endoscopy.Weighted.LogGerm.constantExtraction` proves
`ConstantExtractionStatement` from [LogGerm](LogGerm.md). This is the final
comparison of two expansions on a common split torus. It uses the two given
hypotheses `UniqueModuloError` and `SeparatesConstants` in separate steps.

Let $u,v$ be the representatives supplied by the expansions of $f,g$.
Write $u=c+p$ and $v=e+q$ in general position near one, with $p,q$ in
`positiveSpan`. Let $r,s>0$ be the respective exponents for $f-u$ and $g-v$.

The lemma `equivalent_sub_zero` uses $m=\min(r,s)>0$ on every admissible
domain. Fix its parameter $t>0$. Each point $a$ of this domain satisfies
$|\alpha(a)-1|_F>t d(a)\ge 0$ for every $\alpha\in S$, so it is in general
position. Shrink the neighborhood of one so that $f=g$ on the domain, both
error estimates hold there with constants $A,B>0$, and $d(a)\le 1$. The
last condition follows from $d(a)\to 0$. Thus
\[
  \|u(a)-v(a)\| = \|(g-v)(a)-(f-u)(a)\|
  \le B d(a)^s + A d(a)^r \le (B+A)d(a)^m.
\]
The last inequality holds also at $d(a)=0$ since both exponents and $m$ are
positive. The neighborhood and constants can depend on $t$, while $m$ is
fixed. This proves `Equivalent S d (u - v) 0`.

In general position near one, $u-v$ agrees with $(c-e)\cdot 1-(q-p)$.
This function belongs to `logSpan` since the span contains $1$ and contains
`positiveSpan`. Consequently $u-v$ is a logarithmic germ, so
`UniqueModuloError` gives $u=v$ in general position near one. There we have
$c+p=e+q$, hence $c-e=q-p$. Since $q-p$ belongs to `positiveSpan`,
`SeparatesConstants` forces $c-e=0$. The conclusion $c=e$ requires no
pointwise limit of either function at one.
