# The Weyl-invariant forms of GL_r with value −1 at the coroots: proof

The module `Langlands.Covering.BrylinskiDeligne.KazhdanPattersonFormProof`
proves the proposition
`Langlands.Covering.BrylinskiDeligne.KazhdanPattersonFormStatement.{u}`
of the module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverKazhdanPatterson`;
the theorem is
`Langlands.Covering.BrylinskiDeligne.kazhdanPattersonFormStatement_holds`.
It uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The statement

Let \(k\) be a field, \(r\ge 0\), \(p\) a split pinning of
`GeneralLinear.groupScheme (Fin r) (CommRingCat.of k)` with cocharacter
lattice \(Y\), and \(e : Y \to \mathbb Z^r\) an additive isomorphism with
`GeneralLinear.IsDiagonalCoordinates p e`. Write \(e_a\) for the standard
basis vector `Pi.single a 1` of \(\mathbb Z^r\) and \(Q_c\) for the
Kazhdan–Patterson form `Langlands.Covering.Dual.kazhdanPattersonForm r c`,
\(Q_c(x)=c(\sum_i x_i)^2+\sum_{i<j}x_ix_j\). The theorem proves:

1. for every \(c\in\mathbb Z\) there is a `WeylInvariantQuadraticForm p`
   whose form is \(y\mapsto Q_c(e(y))\);
2. a `WeylInvariantQuadraticForm p` takes the value \(-1\) at the coroot of
   every root if and only if its form is \(y\mapsto Q_c(e(y))\) for some
   \(c\in\mathbb Z\).

No hypothesis is added: the field and \(r\) are arbitrary, and the cases
\(r=0\) and \(r=1\) (where there are no roots) are covered by the same
proof.

## Coreflections are transpositions

The lemma `GeneralLinear.IsDiagonalCoordinates.coreflection_apply` (in the
namespace `Langlands.GroupScheme.GeneralLinear.IsDiagonalCoordinates`)
states: if \(e(\alpha_j^\vee)=e_a-e_b\) with \(a\ne b\), then for every
\(y\in Y\)
\[
e(s_j^\vee y) = e(y)\circ(a\ b),
\]
where \(s_j^\vee\) is `p.rootDatum.coreflection j` and \((a\ b)\) is
`Equiv.swap a b`. The second clause of `IsDiagonalCoordinates` gives
\(a'\ne b'\) with \(e(\alpha_j^\vee)=e_{a'}-e_{b'}\) and
\(\alpha_j(y)=e(y)_{a'}-e(y)_{b'}\). The auxiliary lemma
`KazhdanPattersonFormProof.single_sub_single_injective` shows that
\(e_{a'}-e_{b'}=e_a-e_b\) with \(a\ne b\) forces \(a'=a\) and \(b'=b\)
(compare the coordinates at \(a\) and at \(b\)). By
`RootPairing.coreflection_apply`,
\(e(s_j^\vee y)=e(y)-(e(y)_a-e(y)_b)(e_a-e_b)\), and a comparison of the
coordinates at \(a\), at \(b\) and elsewhere identifies this with
\(e(y)\circ(a\ b)\).

## Part 1: the forms \(Q_c\circ e\) are Weyl-invariant

`isWeylInvariant_kazhdanPattersonForm_comp` proves that the quadratic form
`(Dual.kazhdanPattersonForm r c).comp e.toIntLinearEquiv` satisfies
`IsWeylInvariant p`. By `isWeylInvariant_iff_coreflection` (module
`Langlands.Covering.BrylinskiDeligne.QuadraticForm`) it suffices to check
invariance under every coreflection. The second clause of
`IsDiagonalCoordinates` writes the coroot as \(e_a-e_b\), the lemma above
turns the coreflection into the transposition \((a\ b)\) of coordinates,
and `Dual.kazhdanPattersonForm_comp_perm` gives
\(Q_c(x\circ\sigma)=Q_c(x)\) for every permutation \(\sigma\). The
`WeylInvariantQuadraticForm` of part 1 is this form with this proof, and
its value at \(y\) is \(Q_c(e(y))\) by definition.

## Part 2, "if"

If \(Q(y)=Q_c(e(y))\) for all \(y\), then for a root \(j\) with
\(e(\alpha_j^\vee)=e_a-e_b\), \(a\ne b\),
`Dual.kazhdanPattersonForm_single_sub_single` gives
\(Q(\alpha_j^\vee)=Q_c(e_a-e_b)=-1\).

## Part 2, "only if"

`exists_eq_kazhdanPattersonForm_of_coroot` treats a Weyl-invariant \(Q\)
with \(Q(\alpha_j^\vee)=-1\) for every root \(j\). Let \(q'\) be the
quadratic form \(Q\circ e^{-1}\) on \(\mathbb Z^r\).

* For \(a\ne b\) the third clause of `IsDiagonalCoordinates` gives a root
  \(j\) with \(e(\alpha_j^\vee)=e_a-e_b\), so \(q'(e_a-e_b)=-1\).
* For \(a\ne b\) and this \(j\), Weyl invariance under the coreflection
  \(s_j^\vee\) (`isWeylInvariant_iff_coreflection`) together with the lemma
  on coreflections and `KazhdanPattersonFormProof.single_comp_swap`
  (\(e_a\circ(a\ b)=e_b\)) gives \(q'(e_a)=q'(e_b)\).

If \(r=0\), the lattice \(\mathbb Z^0\) is trivial, so every \(y\) is
\(0\) and \(Q(y)=0=Q_0(e(y))\); the theorem takes \(c=0\). Otherwise fix
\(i_0\) and put \(c=q'(e_{i_0})\); then \(q'(e_a)=c\) for every \(a\).
`KazhdanPattersonFormProof.kazhdanPattersonForm_single` computes
\(Q_c(e_a)=c\) from the diagonal entry \(c\) of
`Dual.kazhdanPattersonMatrix`, and
`Dual.kazhdanPattersonForm_single_sub_single` gives \(Q_c(e_a-e_b)=-1\).
So \(q'\) and \(Q_c\) agree at every \(e_a\) and every \(e_a-e_b\) with
\(a\ne b\).

The lemma `KazhdanPattersonFormProof.quadraticForm_ext_single` shows that
two quadratic forms on \(\mathbb Z^r\) with these agreements are equal. Their
polar bilinear forms agree on the standard basis (`Pi.basisFun`): on the
diagonal \(\operatorname{polar}q(e_a,e_a)=2q(e_a)\)
(`QuadraticMap.polar_self`), and off the diagonal
\[
\operatorname{polar}q(e_a,e_b)=q(e_a)+q(e_b)-q(e_a-e_b),
\]
obtained from `QuadraticMap.polar_neg_right` and `QuadraticMap.map_neg`.
So the polar forms are equal by `LinearMap.BilinForm.ext_basis`. By
`QuadraticMap.toQuadraticMap_polarBilin` each form is half of the diagonal
of its polar form, so \(2q_1=2q_2\), and \(q_1=q_2\) because \(\mathbb Z\)
has no \(2\)-torsion. Hence \(q'=Q_c\), and
\(Q(y)=q'(e(y))=Q_c(e(y))\).

## Mathematical origin

The covers of \(\mathrm{GL}_r\) attached to these forms are those of
D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §0.1: printed p. 39 (PDF p. 6) gives the Weyl group as the
permutation matrices and the torus cocycle
\(\prod_{i<j}(h_i,h'_j)\), and printed p. 41 (PDF p. 8) gives the twist by
\((\det g_1,\det g_2)^c\); together these give the form
\(c(\sum_i y_i)^2+\sum_{i<j}y_iy_j\) (registered source
`kazhdan-patterson-1984-metaplectic-forms`). W. T. Gan and F. Gao, *The
Langlands–Weissman program for Brylinski–Deligne extensions*, Astérisque 398
(2018), §16.2, printed p. 267 (PDF p. 285 of the volume file), describe the
Weyl-invariant bilinear form with \(B(e_i,e_i)=2c\) and
\(B(e_i,e_j)=2c+1\) for \(i\ne j\), note that \(Q(\alpha_i^\vee)=-1\), and
identify the resulting covers with those of Kazhdan–Patterson (registered
source `gan-gao-2018-langlands-weissman-program`). The Lean proof follows
this description: Weyl invariance through the permutation action in
diagonal coordinates, and the converse through the polar form on the
standard basis.
