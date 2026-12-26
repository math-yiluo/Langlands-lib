# Multiplicities for ordinary SL₂

`SL2PacketStatement` specializes the coefficient identity (2) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
X.8.1, pp. 1241–1243, to packet data as in Labesse–Langlands,
*L-indistinguishability for SL(2)*, §6, Propositions 6.7 and 6.8,
pp. 774–775, and their component group formulation on pp. 778–779.
The hypothesis `E.SpectralIdentity m` is precisely that coefficient
identity. The twist is ordinary and the underlying group scheme is
isomorphic over the number field to split SL₂.

Fix a pair $(\nu,c^V)$ and a packet with elementary abelian component
group $C=S^0\backslash S$ of order one, two or four. Write $d=d(\pi)$
for the packet integer, $n(\pi)$ for the
principal stable term and $\langle x,\pi\rangle$ for the product of
local characters. Only finitely many local factors are nontrivial.
The conclusions for every supplied member are

$$
n(\pi)=\frac{d}{|C|},\qquad
m(\pi)=\frac{d}{|C|}\sum_{x\in C}\langle x,\pi\rangle.
$$

Thus the discrete coefficient at the pair is $d$ for the trivial
character and zero otherwise. Order two gives the factor
$(1+\langle x,\pi\rangle)/2$ multiplying $d$ and order four gives
one plus three signs divided by four. The coefficient is read in the
common irreducible spectrum of the discrete formula. The multiplicity
interpretation applies to packets where this coefficient counts the
discrete multiplicity, without an additional virtual Levi contribution.

## Inputs for the specialization

* `SL2Packet` specifies the members under consideration at these labels.
  The identity indexes the principal datum with weight one and stable
  coefficient constant on those members. The other component elements
  index distinct contributing tori, all displayed. Every other datum
  at the level has zero rows on the packet over the chosen labels.
* For each proper datum `TorusCoordinates` compares the two cohomology
  kernel orders, determinant factor, automorphism component order and
  centre factor with a realization of the standard datum of a quadratic
  extension. These are the separate invariants entering the MW weight.
  `SL2CoefficientStatement` computes the weight $1/4$, with the
  normalization of Labesse–Langlands §5, p. 756, before (5.9).
* `SignedRows` gives the transfer of torus characters on the actual
  source rows. Above the pair the unsigned counts add to $2d$ in
  type (a) and $d$ in type (b), the counts $e(\pi)\mu(T')$ on p. 775.
  A count can combine several characters with the same source labels.
  Each count is multiplied by the product of local transfer signs.
* The normalization is fixed by one member with trivial pairing and
  multiplicity $d$ at this level, using the existence input on p. 774.
  The packet, local transfer, counts and normalization are hypotheses
  of the deduction from X.8.1. Construction of the packets and the
  classification of the quadratic data are outside this deduction.
