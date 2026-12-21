# The two weighted triplet sums

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.3–6.5, printed pp. 707–710, compare two presentations of
triplets consisting of an elliptic endoscopic datum, an endoscopic Levi
and the corresponding dual Levi. `TripletSumStatement` gives the equality
of (1) and (2) for a finite family of conjugacy classes equipped with the
orbit descriptions in that argument.

A class `o` has a `TripletBlock` in common matrix coordinates. It includes
ambient and Levi global data `A` and `B` for `D` and `E`, with the
reductivity, Cartan and centre restriction hypotheses of VI.6.2. Write
$M$ for the image of the Levi dual group, $H$ for the image of the
endoscopic Levi dual group, and $U$ for the image of the fixed Levi
centre. The subgroups `N` and `T` stand for the lift of the fixed relative
Weyl group and the triplet stabilizer. The block records the inclusions
used in `TripletMultiplicityStatement`, except for the central intersection
$U\cap T\subseteq H Z(\widehat G)^{\Gamma_F}$, for which it supplies a
`TripletTorus`. The two barred automorphism orders and the Weyl indices
$w=[N:M]$ and $w'=[T\cap\widehat G':H]$ are assumed nonzero. For these
natural number indices, zero would mean infinite index.

The maps `p` and `q` take representatives in (1) and (2) to their class.
`IsTripletOrbit P K T I` asks for a transitive action of $P$ on $I$ in
which an element fixes the chosen point exactly when it belongs to $KT$.
The existential formulation tests this by multiplying on the left by
$k^{-1}$ with $k\in K$. In `TripletBlock.Presents` the first fibre has
this action of $\operatorname{Aut}(D)$ modulo $\widehat G'$. In the second
fibre, the map `r` first records the Levi class, on which $N$ acts modulo
$M$. For each such class the image of $\operatorname{Aut}(E)$ acts on the
remaining choices modulo $U$, with representative stabilizer $T\cap M$.
The statement requires these actions and the choice of blocks. Constructing
them from global conjugacy data is a separate geometric question.

Both representative sets are finite. In each class the first fibre size
times $i(A)/w'$ equals the second fibre size times $i(B)i'(A,B)/w$, with
`mwCoefficient` and `iPrimeLevi` as in `Coefficient.Global`. Consequently
the two sums agree for any complex function on classes, expressing the
conjugation invariance of the function in VI.6.3. The comparison of the
inner parameter sums in (2) and (3) is treated in `LeviParameterSum`.
