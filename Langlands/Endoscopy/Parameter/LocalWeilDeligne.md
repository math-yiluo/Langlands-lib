# Geometric Weil–Deligne coordinates for local GL parameters

`LocalWDClassStatement` says that `localWDClass` is bijective for every prime
$p$, every finite extension $F$ of $\mathbb Q_p$ in universe `u`, every
positive rank $n$ and an independent carrier universe `v`. The map starts with
`LClass .nonarchimedean (localWeilGroup F) n`, the simultaneous conjugacy
classes of representations of $W_F\times\mathrm{SL}_2(\mathbb C)$ with
continuous, elementwise semisimple Weil part and algebraic Deligne part.
There is no boundedness condition. The target `Correspondence.WeilDeligneClass`
uses actual pair isomorphisms, open inertia kernel, Frobenius semisimplicity
and the specified dimension. This file constructs the map and states its
bijectivity.

## Source and conventions

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
§1.5 p. 19 gives the representation conditions and Appendix F.4 pp. 206–207
uses the $W_F\times\mathrm{SL}_2$ classes in the local correspondence. The
statement is a comparison between this model and the Library's pair model,
derived by specializing `WeilDelignePair` to `Weil.Local.Parameters`.
The paper's normalization argument motivates the comparison. F.4 does not
state this coordinate theorem.

Let $d$ assign degree one to geometric Frobenius. `localGeometricNorm` is
`(padicNorm F).norm` evaluated at $w^{-1}$, so `padicNorm_complex` identifies
its complex value with $\nu(w)=q^{-d(w)}$ from `localNormCharacter`. The map
on representatives is

$$r(w)=\phi\left(w,\operatorname{diag}(\nu(w)^{1/2},\nu(w)^{-1/2})\right),
\qquad N=\left.\frac{d}{dz}\right|_{0}\phi\left(1,\begin{pmatrix}1&z\\0&1\end{pmatrix}\right).$$

The square root is positive. This uses the Deligne factor alone.
The contragredient used to express Artin factors by geometric factors in
F.4 is a separate operation. `parameterForget_localWDClass` identifies the
underlying class with `wdClass` in `wdCoordinates.{v}`.

## Construction

`wdWeil_semisimple` applies the matrix lemma `isL_associatedHom` with
one auxiliary slot for the algebraic action. Its `archimedean` index merely
makes the remaining source the group $W$ itself, so the diagonal substitution
acts on the given Deligne representation. The input polynomial is renamed
into that slot. This argument works for any topological group and positive
Weil norm. A squarefree annihilator transports the resulting semisimplicity
through the coordinate equivalence to the lifted space. `localWeilContinuity`
turns `wdPair_continuous` into open inertia kernel. The lift preserves
finrank, and `wdPairEquiv` descends the resulting representatives to classes.
