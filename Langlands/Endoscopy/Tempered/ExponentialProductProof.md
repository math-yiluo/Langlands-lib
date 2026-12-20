# A uniform third-order error for the exponential product

The module `Langlands.Endoscopy.Tempered.ExponentialProductProof` proves the
theorem `Langlands.Endoscopy.Tempered.exponentialProduct` of type
`ExponentialProductStatement`. The data are a nontrivially normed
ultrametric field \(F\) of characteristic zero, a complete ultrametric normed
\(F\)-algebra \(A\), a topological group \(G\), an additive group \(Y\) with a
topological embedding \(i\colon Y\to A\), an injective homomorphism
\(\rho\colon G\to A\), a local chart \(e\) of \(G\) at \(0\in Y\) with
\(\rho(e(x))=\exp(i(x))\) on its source, and a biadditive map \(c\) with
\(i(c(x,y))=\tfrac12(i(x)i(y)-i(y)i(x))\). Write \(B(r)\) for
`chartBall i r`, the elements \(x\in Y\) with \(\|i(x)\|\le r\) when
\(r\ge0\). The theorem gives one constant \(D\ge1\) such that, for all
sufficiently small \(r>0\), the balls \(B(r)\), \(B(Dr^2)\) and
\(B(D^2r^3)\) satisfy every field of `QuadraticChart`.

## Estimates in the ambient algebra

For \(x\in A\) put
\[
 d(x)=\exp x-1,\qquad Q(x)=\exp x-(1+x),\qquad
 C(x)=\exp x-\bigl(1+x+\tfrac12 x^2\bigr),
\]
where \(\tfrac12x^2\) means \((2:F)^{-1}\cdot x^2\). The exponential series
has positive radius of convergence
(`Langlands.HarmonicAnalysis.UnitConjugation.exponentialPositiveRadius`), so
`NormedSpace.hasFPowerSeriesAt_exp_zero_of_radius_pos` and the remainder
bounds `HasFPowerSeriesAt.isBigO_sub_partialSum_pow` for the partial sums
with two and three terms give constants \(a,b\) with
\(\|Q(x)\|\le a\|x\|^2\) and \(\|C(x)\|\le b\|x\|^3\) near \(0\). Set
\[
 D=\max\bigl(1,\ \|(2:F)^{-1}\|,\ a,\ b\bigr).
\]
The private structure `Bounds F D x` records four facts about \(x\): it lies
in the open disk of convergence of the exponential series,
\(\|d(x)\|=\|x\|\), \(\|Q(x)\|\le D\|x\|^2\) and
\(\|C(x)\|\le D\|x\|^3\). The lemma `bounds` shows that `Bounds F D x` holds
for all \(x\) near \(0\). The equality \(\|d(x)\|=\|x\|\) comes from
shrinking to \(D\|x\|<1\): then \(\|Q(x)\|\le D\|x\|^2<\|x\|\) for
\(x\ne0\), and in an ultrametric space a sum of two terms of different norms
has the larger norm, so \(\|d(x)\|=\|Q(x)+x\|=\|x\|\).

## The product estimate

The lemma `estimate` takes \(0<r\le1\) and elements \(x,y,w\) of \(A\)
satisfying `Bounds F D`, with \(\|x\|,\|y\|\le r\) and
\(\exp w=\exp x\exp y\). It proves \(\|w\|\le r\) and
\[
 \bigl\|w-\bigl(x+y+\tfrac12(xy-yx)\bigr)\bigr\|\le D^2r^3 .
\]
First, \(d(w)=d(x)+d(y)+d(x)d(y)\) and \(\|d(x)\|=\|x\|\) give
\(\|w\|=\|d(w)\|\le\max(r,r,r^2)=r\). Next, with \(z=x+y\), the identity
\(w-z=Q(x)+Q(y)+d(x)d(y)-Q(w)\) gives \(\|w-z\|\le Dr^2\). The lemma
`residual` is the exact identity
\[
\begin{aligned}
w-z-\tfrac12(xy-yx)={}&C(x)+C(y)-C(w)+Q(x)d(y)+xQ(y)\\
 &-\tfrac12\bigl((w-z)w+z(w-z)\bigr),
\end{aligned}
\]
which follows from \(\exp w=\exp x\exp y\) by expanding both sides; it uses
only \(\tfrac12(xy-yx)=xy-\tfrac12(xy+yx)\). By the ultrametric inequality
the norm of the right side is at most the largest norm of its terms. The
three cubic remainders have norm at most \(Dr^3\le D^2r^3\). The two mixed
terms have norm at most \(Dr^2\cdot r\) and \(r\cdot Dr^2\). The last term
has norm at most \(\|(2:F)^{-1}\|\cdot Dr^3\le D^2r^3\), because \(D\)
bounds the norm of the scalar \((2:F)^{-1}\).

## From the algebra to the chart

The proof of `exponentialProduct` proceeds as follows.

1. Injectivity of \(\rho\) and \(\rho(e(0))=\exp 0=1=\rho(1)\) give
   \(e(0)=1\).
2. The set \(T\) of \(x\in Y\) in the source of \(e\) with
   `Bounds F D (i x)` is a neighbourhood of \(0\): the source is open, and
   \(i\) is continuous with \(i(0)=0\).
3. The lemma `local_product` uses continuity of
   \((x,y)\mapsto e(x)e(y)\) and of the inverse chart at
   \(e(0)e(0)=e(0)\). It gives a neighbourhood \(V\subseteq T\) of \(0\)
   such that for \(x,y\in V\) some \(w\in T\) has \(e(w)=e(x)e(y)\).
4. Because \(i\) is an embedding, the public lemma
   `ExponentialProduct.eventually_subset` shows \(B(r)\subseteq V\) for all
   sufficiently small \(r>0\). The radius is also taken with \(r<1\) and
   \(Dr<1\). The public lemma `ExponentialProduct.mem_chartBall` unfolds
   membership in \(B(r)\) for \(r\ge0\).

For such \(r\) the fields of `QuadraticChart` are checked as follows.

- `source`: \(B(r)\subseteq V\subseteq T\), and \(T\) lies in the source of
  \(e\).
- `inverse`: \(B(r)\) is a subgroup, so \(-m\in B(r)\). Then \(i(-m)\) and
  \(i(m)\) commute and lie in the disk of convergence, so
  `NormedSpace.exp_add_of_commute_of_mem_ball` gives
  \(\rho(e(-m)e(m))=\exp(-i(m))\exp(i(m))=1\). Injectivity of \(\rho\)
  gives \(e(-m)=e(m)^{-1}\).
- `alternating`: \(i(c(x,x))=\tfrac12(i(x)^2-i(x)^2)=0\), and \(i\) is
  injective.
- `nested`: \(D^2r^3=(Dr)\cdot Dr^2\le Dr^2\) because \(Dr<1\), so
  \(B(D^2r^3)\le B(Dr^2)\).
- `quadratic` and `cubic`: the private lemma `half_bracket_bound` shows
  \(\|i(c(x,y))\|\le D\,\|i(x)\|\,\|i(y)\|\), from submultiplicativity, the
  ultrametric inequality and \(\|(2:F)^{-1}\|\le D\). Hence \(c\) sends
  \(B(r)\times B(r)\) into \(B(Dr^2)\) and \(B(r)\times B(Dr^2)\) into
  \(B(D^2r^3)\).
- `product`: for \(m,n\in B(r)\), step 3 gives \(w\in T\) with
  \(e(w)=e(m)e(n)\). Applying \(\rho\) gives
  \(\exp i(w)=\exp i(m)\exp i(n)\). The lemma `estimate` applied to
  \(i(m),i(n),i(w)\) gives \(w\in B(r)\). Since \(i\) is additive and
  \(i(c(m,n))=\tfrac12(i(m)i(n)-i(n)i(m))\), it also gives
  \(w-(m+n+c(m,n))\in B(D^2r^3)\).

The proof uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
