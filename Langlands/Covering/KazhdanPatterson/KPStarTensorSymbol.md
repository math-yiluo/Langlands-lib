# Quadratic symbols for two spectral fields

`BlockStar.tensor_symbol` gives the contribution from a pair of irreducible
factors in the proof of Zou's Lemma 3.5. The calculation extends the
single-field identity used in `KPDiagonalStarSign` to roots lying in two
possibly different finite extensions of the characteristic-zero
nonarchimedean local field \(F\).

Let \(a\in E^\times\) and \(b\in D^\times\), with \(E,D\) finite over \(F\).
Write \(P,Q\) for the characteristic polynomials of multiplication by
\(a,b\), respectively. Put
\[
 u=(-1)^{\deg Q}Q(-a),\qquad v=(-1)^{\deg P}P(-b).
\]
These evaluations are `shift Q a` and `shift P b`. If both are nonzero,
then with \(N_E,N_D\) denoting norms down to \(F\),
\[
 (a,u)_E(b,v)_D(-1,N_E u)_F=(N_E a,N_D b)_F .
\]
Here `symbol` uses the conic \(x^2-a y^2=b\) to define a sign on field
entries. On units it agrees with the quadratic Hilbert symbol. This lets
us use the same sign on a field factor regardless of which extension
supplies its local field structure.

## Proof

The Steinberg relation applied to \(x/(x+y)\) and \(y/(x+y)\) gives
\((-xy,x+y)=(x,y)\) when both entries and the sum are nonzero.
`symbol_sum` splits the first argument into three factors. Apply this
identity componentwise with \(x=a\otimes 1\), \(y=1\otimes b\) in
\(A=E\otimes_F D\). Indeed, separability gives formal unramifiedness
and hence reducedness after base change. The finite-dimensional algebra
is Artinian, so `IsArtinianRing.equivPi` decomposes it into fields.

`shift_norm` computes \(N_{A/E}(x+y)=u\) by taking the determinant of
multiplication by the sum and using base change for the characteristic
polynomial of multiplication by \(b\). Interchanging the tensor factors
gives the formula over \(D\) with value \(v\). By `norm_pi` the norm is
the product of the component norms, so its nonvanishing excludes a zero
sum in any component. The component images of \(a,b\) are nonzero by
injectivity of the field maps.

`project` combines that norm formula with the projection identity
`symbol_norm` from `EllipticStar.hilbert_norm`. Multiplying over all
components, `tensor_aux` projects the terms with first entries \(x,-1\)
to \(E\) and the term with first entry \(y\) to \(D\). The right side
projects to \((a,N_D b)_E\) by base change of norms. Symmetry and
projection down to \(F\) give the claimed formula.

For use with root fields, `charpoly_root` identifies the multiplication
characteristic polynomial of the tautological root of a monic irreducible
polynomial with that polynomial.
