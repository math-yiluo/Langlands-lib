# Evaluating a finite-coefficient cocycle over a splitting field

Let $F$ have algebraic closure $K$, write $\Gamma=\operatorname{Gal}(K/F)$,
and take an index with subgroup $U$, quotient $Q$ and fixed field $L$.
Suppose the index satisfies `Theta.Splitting` for $c$ with values in $A$.
For a lattice presentation $R$ on $X$ write $\chi_x$ for the character of $A$
corresponding to $x\in X$. This internal construction puts character
evaluations in the relative cochain model of `TateLatticeH2Statement`.

The inclusion $I:L^\times\to K^\times$ (`fromField`) is injective.
Each $\chi_x(a)$ is fixed by $U$, hence has a unique preimage under $I$.
`Splitting.relative` uses representatives of quotient elements to define
$a(q,r)\in\operatorname{Hom}(X,L^\times)$ by
$$I(a(\bar\sigma,\bar\tau)(x))=\chi_x(c(\sigma,\tau)).$$
Multiplicativity in the lattice variable follows by applying $I$ and using
multiplicativity of the character map. The displayed formula holds for
arbitrary lifts by factorization of $c$. This also gives $a(1,1)=1$ when
$c(1,1)=1$.

For number fields the quotient action on $L^\times$ agrees after inclusion
with the action of any lift to $\Gamma$. Assume
$\chi_{\bar\sigma x}(\sigma z)=\sigma(\chi_x(z))$ as furnished by
`Splitting.presentation`. For $q,r,s\in Q$, lift all three arguments and
apply $I$ to the desired identity
$$q\big(a(r,s)(q^{-1}x)\big)\,a(q,rs)(x)=a(qr,s)(x)\,a(q,r)(x).$$
Equivariance changes the first term to the character $\chi_x$ applied to
the translate of the original coefficient. The equation is then the image
of the two-cocycle identity for $c$ under $\chi_x$, with the sides reversed.
