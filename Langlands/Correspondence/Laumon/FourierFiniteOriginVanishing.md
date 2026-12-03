# Vanishing at source infinity on the finite Fourier chart over zero

`finiteFourierOriginChartStalk` denotes degree \(-1\) of the geometric
stalk of the shifted chart vanishing cycles at the source infinity
over the rational target origin. `isZero_finiteFourierOriginChartStalk`
uses the finite-cycle rank formula of Laumon, Corollaire (2.3.2.3)(ii),
printed p. 160. For a curve-perverse input \(K\), it deduces that the
stalk is zero when the signed slope rank and Swan conductor of \(K\)
at infinity both vanish on \([0,1)\).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

The proof applies `FourierFiniteCycleRankStatement` to \(a=0\) over the
ground field and uses `fourierBaseChangePoint_zero` to identify the point.
The rank formula gives the finiteness of the stalk and identifies its
dimension with the negative signed slope rank plus the signed slope
Swan conductor. `Profinite.PadicAlgCl.constRingHom` identifies the global
coefficient ring with the field \(\overline{\mathbf Q}_{\ell}\), so
finiteness and dimension zero imply `IsZero` of the stalk module.

`isZero_finiteFourierOriginChartStalk_zeroExtendedShift` applies this
argument to \(K=j_!F[1]\) for a lisse sheaf \(F\) on \(\mathbf G_m\).
The published perversity theorem supplies the perverse hypothesis.
Disjointness of the completed infinity slope support of \(F\) from
\([0,1)\) makes every slope summand on that interval zero. The two
zero-extension slope formulas then give the vanishing of the signed
rank and Swan conductor.
