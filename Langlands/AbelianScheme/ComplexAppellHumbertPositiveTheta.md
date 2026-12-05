# Theta coordinates with the Appell–Humbert factor

`ComplexIntegralAlternatingForm.toRiemannForm` uses `negRiemannForm` to negate the real and lattice forms.
An alternating form \(E\) with \(E(ix,x)>0\) then gives the Riemann positivity
condition \((-E)(x,ix)>0\). `ComplexIntegralAlternatingForm.multiple` scales the
two forms by the same natural number and preserves the agreement on lattice
vectors, alternation and invariance under multiplication by \(i\).

`ComplexIntegralAlternatingForm.exists_appellHumbert_embedding` applies
`ThetaForm.exists_embedding_with_factor` to `ThetaForm.ofRiemann` of that
Riemann form. For \(H(x,y)=E(ix,y)+iE(x,y)\), alternation and invariance under
multiplication by \(i\) give `ThetaForm.ofRiemann` as \(2H\). Tripling this
form gives \(6H\). Thus the homogeneous coordinates have the canonical
factor of \(6E\) with semicharacter \(1\), and the theta theorem gives their
nonvanishing as a vector, separation of lattice cosets and separation of
tangent vectors.

D. Mumford, *Abelian Varieties* (Oxford University Press, 1970), §2,
printed p. 20 (PDF p. 15), gives the canonical factor of automorphy.
Theorem of Lefschetz in §3, printed pp. 29–33 (PDF pp. 19–21), uses the
third power of the input theta bundle. The doubled form in this module
has even imaginary part on periods, which permits the constant
semicharacter. The retained scan is `mumford-abelian-varieties-full-scan`,
SHA-256 `9541a2e454c78920d4a41b4a78cac36544cd83e99bd1a221e55f25e3f247dcc3`.
