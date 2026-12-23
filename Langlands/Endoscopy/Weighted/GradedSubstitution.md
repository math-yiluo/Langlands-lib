# Changes of weighted coordinates tangent to the identity

Let $k$ be a field and assign each variable $X_i$ a positive integer weight
$w_i$. Write $L$ for the usual degree-one component on the polynomial ring.
`GradedSubstitution.Tangent` requires that $y_i$ be homogeneous of weight
$w_i$ with $L(y_i)=X_i$. For finitely many variables `Tangent.bijective`
proves that substitution $X_i\mapsto y_i$ is bijective. This permits
changing a system of homogeneous generators by lifting linear terms.

The elementary calculation `linear_mul` gives $L(pq)=p(0)L(q)$ if $q(0)=0$.
It follows by induction on $p$, using $L(pX_i)=p(0)X_i$. Any substitution
$f$ with $f(X_i)(0)=0$ preserves the constant coefficient. The same induction
therefore yields $L(f(L(p)))=L(f(p))$ in `linear_subst`. Also $L$ preserves
weighted homogeneity since taking a component only restricts the support.

The key step `nonlinear_mem` puts $p-L(p)$ in every subalgebra containing
all variables of weight less than $n$, for $p$ homogeneous of weight $n$.
Reduce by addition to a monomial. If any variable appearing has weight at
least $n$, removing one copy leaves weight zero, hence no other factor by
positivity. The monomial is then linear. Otherwise all its variables already
belong to the subalgebra, as does its linear term.

Apply this to $y_i$ in the range of the substitution. By induction on $w_i$
the range contains $y_i-X_i$, hence also $X_i$, proving surjectivity even
for infinitely many variables. With finitely many variables the polynomial
ring is Noetherian, so a surjective endomorphism is injective.
