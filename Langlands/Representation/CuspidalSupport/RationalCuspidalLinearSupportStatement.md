# Cuspidal support for an open-subgroup invariant linear map

`Langlands.CuspidalSupport.GeneralCoefficients.RationalCuspidalLinearSupportStatement`
uses the group $H=G(F)$ of rational points of a connected reductive group
over a nonarchimedean local field of either characteristic. It uses the
rational point topology `pointTopology` and the full abstract center $Z(H)$.
Let $R$ be a commutative ring and let $V$ be a smooth $R$-representation of
$H$. The four universes of $F,R,V$ and the target module $W$ are independent.

`HasZeroProperJacquetCoinvariants` means that for each rational parabolic
inclusion $p:P\to G$ which is not an isomorphism and each geometric
unipotent radical $n:U\to P$, the coinvariants for the image of
$U(F)\to G(F)$ vanish. The ordinary Jacquet quotient by the span of
$u x-x$ is zero exactly when it is subsingleton. Over the complex numbers
this is the same condition by definition as
`Langlands.Aubert.General.RepresentedParabolic.HasZeroProperJacquetCoinvariants`.

The statement has two assertions.

1. For any maximal split torus and generic cocharacter, it suffices and is
   necessary to test the standard radicals indexed by finite subsets omitting
   some simple root. In particular an empty simple system requires no test.
2. Under this vanishing condition, let $L:V\to W$ be any $R$-linear map
   satisfying $L(\rho(j)x)=L(x)$ for every $x$ and every element $j$ of some
   open subgroup. For each $v\in V$ the set
   $$\{g Z(H)\mid L(\rho(g)v)\ne 0\}$$
   is compact in $H/Z(H)$. This is the image of the nonzero locus upstairs.
   The values need not descend to the quotient. No topology on $W$, central
   character, irreducibility or admissibility is required.

## Origin and scope

Henniart and Vignéras, *Representations of a reductive p-adic group in
characteristic distinct from p*, arXiv:2010.06462v3
(`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`),
Definition 4.1 on p. 15, gives the field-coefficient cuspidality condition.
Definition 4.5 on p. 16 concerns subquotients of induction and is separate.
Section 3.3 on pp. 8–9, Proposition 3.10 on pp. 9–10 and Proposition 4.10(ii)
on p. 16 motivate the two choices of $L$ given by a normalized average
when defined, and by a smooth functional.

The ring and vector-valued formulation is a derived statement. Rational
standardization conjugates the radical to the standard family. The Cartan
bound `IsCartanLatticeModel.exists_coefficient_pairing_bound` uses only
membership in the ordinary relation spaces and invariance of $L$. Finite
coset covers of compact sets allow the two outside Cartan factors, and
`cartanDetectionModulo_center` detects the quotient classes from bounded
simple-root coordinates. Right invariance under an open subgroup fixing $v$
makes the projected support closed. These steps explain why no averaging
hypothesis is needed for this statement itself.
