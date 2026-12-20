# Conjugation, compact intertwiners and the half-lattice average

`Langlands.Endoscopy.Tempered.bracketPhase` proves
`BracketPhaseStatement`. The page of that statement gives its source and
explains its hypotheses. The proof is elementary group theory in the
chart. Its auxiliary lemmas are private and live in the namespace
`BracketChart`; each takes the hypothesis `h : BracketChart C a e L M Z J b α`.

Write \(C=(K,\eta,f)\) and set \(k_x=ae(x)a^{-1}\) for \(x\in L\). By
the image condition `image` this lies in \(K\); `elt` is this element
of \(K\).

## Coordinates and the transformation law

- `coordinates`: every \(k\in K\) equals some \(k_x\). Conjugation by
  \(a\) is surjective, so \(k=aga^{-1}\) for some \(g\), and `image`
  gives \(g=e(x)\) with \(x\in L\).
- `eq_of_error`: if \(x-y\in J\) then \(\alpha(x)=\alpha(y)\), because
  \(\alpha(x-y)=\alpha(x)/\alpha(y)\) and `error` gives
  \(\alpha(x-y)=1\).
- `shift`: take \(m\in M\) and \(x\in L\). The hypothesis `linearize`
  supplies \(y,v\in L\) with \(e(y)=e(m)e(x)e(m)^{-1}\),
  \(e(v)=e(y)e(x)^{-1}\), \(v\in 2L+Z\), and errors
  \(y-(b(m,x)+x)\) and \(v-b(m,x)\) in \(J\). By `eq_of_error` and
  additivity of \(\alpha\),
  \(\alpha(y)=\alpha(b(m,x))\alpha(x)\) and
  \(\alpha(v)=\alpha(b(m,x))\). Since conjugation by \(a\) is a
  homomorphism, \(k_y=k_vk_x\). As \(v\in 2L+Z\), the hypothesis `deep`
  gives \(\eta(k_v)^{-1}=\alpha(v)\). Hence
  \[
    \eta(k_y)^{-1}=\alpha(b(m,x))\,\eta(k_x)^{-1}.
  \]
- `product`: with \(k_m=ae(m)a^{-1}\), which need not lie in \(K\),
  the relation \(e(y)=e(m)e(x)e(m)^{-1}\) gives
  \(k_yk_m=k_mk_x\).

## The intertwining criterion

`criterion` proves, for \(m\in M\), that `C.Intertwines` holds for
\(k_m\) if and only if \(m\in L+Z\). By `dual`, membership in \(L+Z\)
is equivalent to \(\alpha(b(m,x))=1\) for every \(x\in L\).

- If \(k_m\) intertwines, fix \(x\in L\) and take \(y\) from `shift`.
  By `product`, intertwining gives \(\eta(k_y)=\eta(k_x)\). The
  displayed formula then reads
  \(\eta(k_x)^{-1}=\alpha(b(m,x))\eta(k_x)^{-1}\), and right
  cancellation gives \(\alpha(b(m,x))=1\).
- Conversely, let \(k,l\in K\) with \(kk_m=k_ml\). By `coordinates`,
  \(l=k_x\) for some \(x\in L\). Take \(y\) from `shift`. Comparing
  with `product` and cancelling \(k_m\) on the right gives \(k=k_y\).
  The displayed formula with \(\alpha(b(m,x))=1\) gives
  \(\eta(k_y)^{-1}=\eta(k_x)^{-1}\), so \(\eta(k)=\eta(l)\).

## The final assertion

Let \(p\) be an additive map with \(p(L)\subseteq L\) and \(p(Z)=0\),
and let \(m\in M\) satisfy \(p(m)=m\) with \(k_m\) intertwining. By
`criterion`, \(m=l+z\) with \(l\in L\) and \(z\in Z\). Then
\(m=p(m)=p(l)+p(z)=p(l)\in L\), and `image` gives \(k_m\in K\).

## The finite average

`common` proves the first conclusion, `CommonPhase` for the pullback
\(g\mapsto f(aga^{-1})\) along `Distribution.conjugationHomeomorph a`
and the function \(x\mapsto\mu(K)^{-1}\alpha(x)\).

- Finiteness. As \(M\) is compact and \(L\) is open, the subgroup
  \(L\cap M\) is open in \(M\). So the quotient
  \(Q=M/(L\cap M)\) is finite (`AddSubgroup.quotient_finite_of_isOpen`).
  The finite group of `CommonPhase` is `Multiplicative Q`. Choose a
  representative \(r(q)\in M\) of each class, and conjugate by
  \(e(r(q))\).
- Support. If \(f(aga^{-1})\neq0\) then \(aga^{-1}\in K\) by
  `off_group`, hence \(g\in e(L)\) by `image`.
- Reflection (`reflect`). If \(e(m)ge(m)^{-1}=e(x)\) with \(x\in L\)
  and \(m\in M\), apply `shift` to \(-m\in M\) and \(x\). By `inverse`,
  \(e(-m)=e(m)^{-1}\), so the resulting \(y\in L\) satisfies
  \(e(y)=e(m)^{-1}e(x)e(m)=g\). Thus \(g\in e(L)\).
- The character (`phase`). For fixed \(x\in L\), the character
  \(m\mapsto\alpha(b(m,x))\) of \(M\) is trivial on \(L\cap M\): for
  \(m\in L\subseteq L+Z\), `dual` gives \(\alpha(b(m,x))=1\). It
  therefore descends to a character \(\chi\) of \(Q\) with
  \(\chi(\bar m)=\alpha(b(m,x))\).
- The phases. For each class \(q\), `shift` with \(m=r(q)\) gives
  \(y\in L\) with \(e(y)=e(m)e(x)e(m)^{-1}\),
  \(\alpha(y)=\chi(q)\alpha(x)\) and
  \(\eta(k_y)^{-1}=\chi(q)\eta(k_x)^{-1}\). Since
  `on_group` gives \(f(k)=\mu(K)^{-1}\eta(k)^{-1}\) on \(K\), both
  functions change by the same factor \(\chi(q)\).
- Agreement on the trivial locus. If \(\chi=1\) then
  \(\alpha(b(m,x))=1\) for every \(m\in M\). The lemma
  `deep_of_trivial` then gives \(x\in 2L+Z\). By `half` write \(x=u+u\)
  with \(u\in M\). For \(z\in L\) write \(z=v+v\) with \(v\in M\).
  Biadditivity and `skew` give \(b(u,z)=-b(v,x)\), so
  \(\alpha(b(u,z))=\alpha(b(v,x))^{-1}=1\). By `dual`, \(u=l+z'\) with
  \(l\in L\) and \(z'\in Z\), and \(x-(l+l)=z'+z'\in Z\). Now `deep`
  gives \(\eta(k_x)^{-1}=\alpha(x)\), and `on_group` gives
  \(f(k_x)=\mu(K)^{-1}\alpha(x)\).

The theorem `bracketPhase` combines `common`, `criterion` and the final
assertion.
