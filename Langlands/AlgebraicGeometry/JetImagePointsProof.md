# Geometric points in polynomial images of finite jet spaces

`Langlands.AffineJet.jetImagePoints` proves `JetImagePointsStatement` from
`Langlands.AlgebraicGeometry.JetLoci`. Write $S=J\times\mathrm{Fin}(N)$,
$R=k[X_s\mid s\in S]$ and $g_s=\texttt{jetPolynomials}\ N\ f\ s$.
The proof works for every truncation length, including zero.

## Evaluation over an extension

Let $\varphi:k\to K$ be a field homomorphism. Mapping the coefficients
of the universal series tuple from $R$ to $K[X_s\mid s\in S]$ preserves
that tuple. The coefficients below degree $N$ are variables and the others
are zero. The lemma `map_jetPolynomials` passes this identity through
polynomial evaluation and extraction of each power series coefficient.
Thus the polynomials obtained from $f$ after extending coefficients are
the images of the $g_s$ under `MvPolynomial.map φ`.

The map on rings for `jetMorphism` sends $X_s$ to $g_s$. Composing it
with evaluation at $z$ via $\varphi$ gives evaluation at the output tuple
$F(z)$, as `eval₂Hom_comp_jet` checks on constants and variables. Taking
kernels proves the asserted equality of scheme points. This also gives
image membership from any lift $z$ in the statement.

## Lifting a specified tuple

Now let $K$ be algebraically closed. Suppose $q\in Z$ maps to the kernel
of evaluation at $y$. Equality of kernels need not determine the tuple
$y$ over $k$, so `lift_tuple` keeps track of the chosen evaluation map.

1. The target ring has maps to $K$ by evaluation at $y$ and to $\kappa(q)$
   by substitution of $g$ followed by the residue map. Their kernels are
   the same prime $p$. The lemma `common_field` uses `Ideal.ResidueField.lift`
   to make both fields extensions of $\kappa(p)$. Their tensor product
   over that field is nonzero. Quotienting by a maximal ideal gives a
   field $D$ in which the two target maps agree.
2. Evaluate $K[X_s\mid s\in S]$ in $D$ using the embedding of $K$ and
   the images of the source variables in $\kappa(q)$. On $R$ this is the
   residue map followed by the embedding of $\kappa(q)$. Thus its kernel
   $P$ contracts to $q$. Agreement of the two target maps puts every
   polynomial $\varphi_*(g_s)-y_s$ in $P$.
3. Let $W$ be the inverse image of $Z$ under contraction to $R$. It is
   locally closed and contains $P$. The lemma `specialize` takes a closed
   point of $W\cap V(P)$ using `nonempty_inter_closedPoints` in the
   Jacobson spectrum of the polynomial ring in finitely many variables
   over $K$. By `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal`
   its ideal is the kernel of evaluation at some $z\in K^S$.

Membership in $W$ gives `point φ z ∈ Z`. Containment of $P$ preserves
all the fibre equations, so evaluation gives $F(z)=y$ coordinate by
coordinate.
