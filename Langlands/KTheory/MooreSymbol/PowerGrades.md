# The \(p\)-th power map on principal unit levels

Notation is that of `Langlands.KTheory.MooreSymbol.UnitLevels`: \(\nu\) is the
normalized valuation of the nonarchimedean local field \(F\), \(U_m\) the
\(m\)-th unit level and \(\gamma_m(x)\) (`grade F π m x`) the residue of
\((x-1)/\pi^m\) for a uniformizer \(\pi\).

`mem_unitLevel_of_valuation_div_le` shows that \(x\in U_n\) for \(n\ge1\) as
soon as \((x-1)/\pi^n\) is integral.

## The graded formula

`pow_prime_mem_unitLevel_and_grade`: let \(p\) be a prime, \(m\ge1\), and let
\(L\) be a level with \(m\le L\le pm\) and \(\nu(p)\le\exp(-(L-m))\). For
\(w\in U_m\) with coordinate \(\gamma=\gamma_m(w)\),
\[
w^p\in U_L,\qquad
\gamma_L(w^p)=\overline{p/\pi^{L-m}}\;\gamma
  +\overline{\pi^{pm-L}}\;\gamma^p ,
\]
where the bar is `fieldResidue F`.

Proof. Write \(w=1+x\) with \(x=\pi^m a\) and \(a\) integral. Then
\[
\frac{w^p-1}{\pi^L}=\frac{p}{\pi^{L-m}}\,a+\pi^{pm-L}a^p+\frac{R}{\pi^L},
\qquad R=(1+x)^p-(1+px+x^p).
\]
By `valuation_add_pow_prime_sub_le`, \(\nu(R)\le\nu(p)\exp(-2m)
\le\exp(-(L+m))\), so \(R/\pi^L\) has valuation less than one and residue
zero. The two remaining terms are integral, which gives both membership and the
formula.

The three cases of Milnor's Lemma A.4 (J. Milnor, *Introduction to Algebraic
K-Theory*, Appendix, printed pp. 167–168) are specializations: with \(e\) the
order of \(p\), \(L=pm\) when \(pm< m+e\) or \(p=0\) in \(F\) (coordinate
\(\gamma^p\)), \(L=m+e\) when \(pm>m+e\) (coordinate \(\bar\varepsilon\gamma\)
with \(\varepsilon=p/\pi^e\)), and \(L=pm=m+e\) (coordinate
\(\gamma^p+\bar\varepsilon\gamma\)).

`pow_prime_grade_of_natCast_eq_zero` is the case \(p=0\) in \(F\), with
\(L=pm\): then \(w^p\in U_{pm}\) and \(\gamma_{pm}(w^p)=\gamma_m(w)^p\).
