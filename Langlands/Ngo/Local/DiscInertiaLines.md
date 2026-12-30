# Galois action and reduction of directions of toral lines

`Langlands.Ngo.Local.DiscInertiaLinesStatement` gives a rank bound using
the cameral conductor of Ngô §3.7. It is a derived result about the split
toral Lie algebra.

Let \(K\) be infinite, \(\Omega\) the separable closure of \(K((t))\)
and \(X\) the character lattice of a root datum with finite Weyl group.
Fix a toral point \(x\) over \(\Omega\) with free orbit in the sense of
`HasFreeOrbit`. Put \(\Gamma=\operatorname{Gal}(\Omega/K((t)))\), the full
absolute Galois group denoted by `Inertia K` in Lean. When \(K\) is
algebraically closed, as in the geometric setting of Ngô §3.7, this group
is inertia. Write \(\pi\) for the cameral monodromy on \(\Gamma\). Let a ring
\(R\) have maps \(e:R\to\Omega\) and \(s:R\to K\) such that
\(\sigma(e(a))=e(b)\) implies \(s(a)=s(b)\) for every \(\sigma\in\Gamma\).

For finitely many additive maps \(d_j:X\to R\), suppose the lines
\(x+u\,e d_j\) are given as toral points for every \(u\in K\), with
every \(\sigma\in\Gamma\) fixing their values on the Weyl invariant ring. Then
\(\sigma(e d_j(m))=e d_j(\pi(\sigma)m)\) for all \(\sigma\in\Gamma\) and every character \(m\).
In particular, each reduced direction \(s d_j\) is invariant under the
image of \(\pi\).

If the columns of a matrix \(A\) are the images of these reduced
directions under one \(K\)-linear map on \(\operatorname{Hom}_{\mathbb Z}(X,K)\),
then \(\operatorname{rank} A+c\leq\operatorname{rank}_{\mathbb Z}X\), with
\(c\) the codimension of the subspace of the toral Lie algebra fixed by
\(\pi(\Gamma)\), as in `cameralConductor`. An application to an integral kernel pairing
requires a construction of the lines and the map producing the columns.
