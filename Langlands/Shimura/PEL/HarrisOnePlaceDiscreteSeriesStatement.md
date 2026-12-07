# Harish-Chandra's discrete-series count for the one-place Harris matrix packet

`HarrisOnePlaceDiscreteSeriesStatement` states Harish-Chandra's count of the
discrete series of \(G=U(n-1,1)\) with a fixed central character and a fixed
regular integral infinitesimal character. The file states this and does not
prove it.

## The statement

The group is `HarrisUnitaryGroup n Unit ()`, the unitary group of the Hermitian
form of signature \((n-1,1)\) on \(\mathbb C^n\), whose last coordinate is the
negative one. Its complexified Lie algebra is `HarrisUnitaryLieAlgebra n Unit`,
a copy of \(\mathfrak{gl}_n(\mathbb C)\). The statement quantifies over

- \(n>0\) and a Haar measure \(\mu\) on \(G\);
- a nonzero complex vector space \(V_0\) with a Lie algebra action \(\xi\) of
  the complexified Lie algebra;
- a character \(\eta\) of the centre of \(G\);
- a weakly decreasing integral weight \(w:\{0,\dots,n-1\}\to\mathbb Z\).

It assumes two things. First, every central element whose matrix is the scalar
\(t\cdot 1\), with \(|t|=1\), acts through \(\eta\) by \(t^{\sum_p w(p)}\).
Second, the centre of the enveloping algebra of \(\mathfrak{gl}_n(\mathbb C)\)
acts on \(V_0\), through `harrisMatrixPlaceLie n Unit ()`, by the scalars
`VermaShifted.character n (fun p => (w p.rev : ℂ))`. The map
`harrisMatrixPlaceLie` reverses the matrix indices. So this scalar character
is the infinitesimal character of the irreducible finite-dimensional
representation of \(\mathfrak{gl}_n(\mathbb C)\) of highest weight \(w\). Its
Harish-Chandra parameter is \(\lambda=w+\rho\), with
\(\rho_p=(n-1)/2-p\). The coordinates of \(\lambda\) strictly decrease, so
\(\lambda\) is regular.

The conclusion is a bijection between
`HarrisMatrixPacketClasses.{0,a,h} n Unit () μ η ξ` and
`HarrisWeylQuotient () hn`. The first type consists of the bounded-equivalence
classes of the representations `HarrisMatrixRealRepresentation` that satisfy
`IsHarrisMatrixPacketMember`. Each such representation is an irreducible,
admissible continuous representation on a Hilbert space, together with the
differentiated action on its vectors that are finite for the compact subgroup.
Packet membership asks for three things:

- the action is unitary, and the matrix coefficients of compact-finite vectors
  are square-integrable for \(\mu\);
- the centre acts through \(\eta\);
- the centre of the enveloping algebra acts by the same scalars as on \(V_0\).

The second type is the set of right cosets of the stabilizer of the last index
in the permutations of \(\{0,\dots,n-1\}\), indexed by the one-point type. This
is the model of \(W_K\backslash W\) for \(K=U(n-1)\times U(1)\). The theorem
`harrisWeylQuotientCard` in `HarrisKottwitzWeylQuotient` proves
`Nat.card (HarrisWeylQuotient d hn) = n` for every index type. A bijection with
this type therefore records exactly that there are \(n\) packet classes.
The statement does not fix Harish-Chandra's parametrization of the classes by
Weyl cosets.

The space \(V_0\) must be nonzero. If \(V_0=0\), every scalar acts on \(V_0\)
as every other, so the infinitesimal-character condition on packet members
would impose no condition beyond the centre of the enveloping algebra acting
by scalars.

## Origin

The statement is derived from Harish-Chandra, *Discrete series for semisimple
Lie groups II. Explicit determination of the characters*, Acta Math. 116
(1966), 1–111. Let \(G\) be an acceptable connected semisimple group with a
compact Cartan subgroup \(B\), complex Weyl group \(W\) and real Weyl group
\(W_G\). Let \(L\) be the character lattice of \(B\) and \(L'\) the set of its
regular elements (printed p. 3, §1). For \(\lambda\in L'\), let
\(W(\lambda)\) be the set of \(s\in W\) with \(s\lambda\in L\) (printed
p. 84). Theorem 15 (printed p. 94) gives, for each \(\lambda\in L'\), the
number \([W(\lambda)][W_G]^{-1}\) of discrete classes whose infinitesimal
character is \(\chi_\lambda\). Theorem 16 (printed p. 96) attaches to every
\(\lambda\in L'\) a discrete class \(\omega(\lambda)\). Every discrete class
arises this way, and \(\omega(\lambda_1)=\omega(\lambda_2)\) exactly when
\(\lambda_1\) and \(\lambda_2\) are conjugate under \(W_G\).

These theorems give the statement for \(U(n-1,1)\) as follows.

1. The group \(S=SU(n-1,1)\) is connected and semisimple and has a compact
   Cartan subgroup, the diagonal torus. Its complexification
   \(SL_n(\mathbb C)\) is simply connected, so \(S\) is acceptable. Its complex
   Weyl group is the symmetric group \(W=S_n\). Its real Weyl group \(W_S\) is
   \(S_{n-1}\times S_1\), the permutations that preserve the signature blocks.
2. The map \(U(1)\times S\to G\), \((t,g)\mapsto tg\), is onto, and its kernel
   is finite. An irreducible representation of \(G\) whose centre acts by
   \(\eta\) is determined by its restriction to \(S\), and this restriction is
   irreducible. Because the centre of \(G\) is compact, square-integrability on
   \(G\) and on \(S\) agree. Conversely, a discrete class of \(S\) extends to
   \(G\) with central character \(\eta\) exactly when its central character
   on the scalars of \(S\), the \(n\)-th roots of unity, agrees with \(\eta\).
   The infinitesimal character on \(\mathfrak{gl}_n\) is fixed by its
   restriction to \(\mathfrak{sl}_n\) together with the derivative of \(\eta\)
   on the scalars.
3. The integral weight \(w\) gives a regular element \(\lambda=w+\rho\) of
   \(L'\) for \(S\); here \(\rho\) lies in \(L\) because \(S\) is acceptable.
   The character lattice \(L\) of the diagonal torus of \(SU(n)\) is stable
   under the permutations \(W=S_n\), so \(W(\lambda)=W\), and Theorem 15
   gives \(n!/(n-1)!=n\) discrete classes of \(S\) with infinitesimal
   character \(\chi_\lambda\). By Theorem 16 they are the classes
   \(\omega(s\lambda)\), one for each coset \(W_S s\); regularity of
   \(\lambda\) is what makes these classes distinct. On a scalar
   \(\zeta\cdot 1\) of \(S\), the class \(\omega(s\lambda)\) acts by
   \(\zeta^{\sum_p (s\lambda-\rho)_p}=\zeta^{\sum_p w(p)}\). Here
   \(\sum_p\rho_p=0\), and permuting coordinates does not change their sum.
   This agrees with \(\eta\), so each of the \(n\) classes extends to exactly
   one packet class of \(G\).

For \(n=1\) the group \(G\) is the circle group, \(S\) is trivial, and the
unique packet class is the character \(\eta\).

The hypotheses on \(\eta\) and \(\xi\) have the same form as the conclusions of
`HarrisMatrixPacketParametersStatement` in `HarrisKottwitzMatrixPacketParameters`.
That statement computes the central character and infinitesimal character of
Harris matrix packet members at one real place, in terms of the dual weights of
the coefficient.
