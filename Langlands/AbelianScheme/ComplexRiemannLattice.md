# Integral Riemann lattices from rational forms

Let \(V\) be a finite-dimensional rational vector space with a rational
bilinear form \(B\), and let
\(e:\mathbb{R}\otimes_{\mathbb{Q}}V\to\mathbb{C}^d\) be a given
real-linear isomorphism. Write \(B_{\mathbb{R}}\) for the real scalar
extension of \(B\) and \(B'(x,y)=B_{\mathbb{R}}(e^{-1}x,e^{-1}y)\) for
the transported form on \(\mathbb{C}^d\).

A `ComplexRiemannLattice e B` consists of:

- a discrete full \(\mathbb{Z}\)-lattice \(\Lambda\subset\mathbb{C}^d\);
- the equality of its rational span with the image of
  \(v\mapsto e(1\otimes v)\);
- a `ComplexRiemannForm` on \(\Lambda\);
- the equality of the real form of that Riemann form with \(B'\), so its
  pullback along \(e\) is \(B_{\mathbb{R}}\).

`complexRiemannLattice` constructs one from three hypotheses on the real
form:

- \(B_{\mathbb{R}}\) is alternating;
- \(B'(ix,iy)=B'(x,y)\) for all \(x,y\in\mathbb{C}^d\);
- \(B'(x,ix)>0\) for every nonzero \(x\in\mathbb{C}^d\).

Integrality alone does not give these properties: the zero form is
integral on every lattice and is not positive. The construction scales
a rational basis of \(V\) by the product \(D\) of the denominators of
its Gram matrix. Each Gram entry \(q\) becomes \(D^2q\), an integer, and
bilinearity extends integrality to the integer span of the scaled basis.
The scaled basis has the same rational span. Its image under \(e\) is a
real basis of \(\mathbb{C}^d\), so its integer span \(\Lambda\) is
discrete and full. The integral form on \(\Lambda\) is defined by the
integer values of \(B'\). Its real form \(B'\) is alternating,
\(i\)-invariant and positive by the three hypotheses.

Milne, *Introduction to Shimura varieties* (in *Harmonic Analysis, the
Trace Formula, and Shimura Varieties*, 2005), §6, Proposition 6.5 and
Theorems 6.7–6.8, printed pp. 318–319, defines a Riemann form as an
integral alternating form on the lattice whose real extension \(\psi\)
is \(J\)-invariant with \(\psi(x,Jx)>0\) for nonzero \(x\). These are
the data used for projectivity and algebraization. Here \(J\) is
multiplication by \(i\) in the given coordinates. The construction
supplies the lattice for Riemann algebraization of rational polarized
Hodge data in the complex PEL setting of Kottwitz, *Points on some
Shimura varieties over finite fields* (1992), §8, printed pp. 398–400.
The lattice constructed here is a global integral lattice. Kottwitz's
separate self-dual \(\mathbb{Z}_p\)-lattice belongs to the prime-to-\(p\)
moduli problem and is not constructed here.
