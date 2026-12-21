# Degree-one divisors of rational translates

`Langlands.Stabilization.Ordinary.Local.PrimitiveTranslateStatement`
is an auxiliary number field assertion for the idèle class argument in
Arthur, *A stable trace formula III*, §8, proof of Lemma 8.1,
pp. 120–121, between (8.5)–(8.6) and (8.7), and proof of Lemma 8.2,
p. 127. It is derived for an elementary approach to the injectivity
of restriction used there. Arthur appeals to equidistribution.

Given \(a\in K^\times\), the statement gives integral \(x,y\) with
\(y\ne 0\) and \(x=ay\). Outside one finite set of prime ideals
\(\mathfrak q\) of \(\mathcal O_K\), for **all** integers \(m,n\) with
\(n\notin\mathfrak q\),
\[
 \mathfrak q\mid (nx+m)(ny+m)
 \quad\Longrightarrow\quad N\mathfrak q\text{ is prime}.
\]
Here \(N\) is the absolute ideal norm. Prime absolute norm means
residue degree one over the underlying rational prime.

The idea is to arrange that both representatives generate \(K\) over
\(\mathbb Q\). Away from finitely many rational primes, the reduction
of each generator generates the residue field over its prime field.
A relation \(nx+m=0\) in that field with \(n\) invertible forces the
reduction of \(x\) to lie in the prime field, and likewise for \(y\).

For the application, this controls the local unit condition for
\((x+r)/(y+r)\) as the rational shift \(r=m/n\) varies. At places where
\(r\) tends to zero the ratio approaches \(a\). Where its absolute
value tends to infinity the ratio approaches \(1\). The assertion here
concerns only the choice of representatives and the uniform bound on
the exceptional set. It makes no assertion about density in an idèle
class group.
