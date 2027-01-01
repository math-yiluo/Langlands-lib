# The central parameter in the particular case

`Langlands.Stabilization.Descent.ParticularLiftStatement` states the
parameter calculation for the maximal term of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.9.7,
pp. 931–932. It uses the pairs of VII.1.1, the change of VII.1.7,
the exceptional locus of VII.3.3 and the refinement of VII.5.1,
pp. 812–814. The statement is a deduction in the Library's parameter
coordinates. This file gives no proof.

## The comparison at a family index

Fix an expansion `E`, a torus refinement `K` and an index `j` in the
endoscopic family. Put \(C=E.C\), \(B=E.B(\mathrm{inl}\ j)\) and
\(f=E.P.\mathrm{norm}\ E.i\ j\). The change sends parameters from \(B\)
to \(C\). Its torus function is bijective and its restriction on the
Galois group is the identity by `E.P.endoscopic`.

`ParticularLift.Comparison f` specifies the additional data needed from
the realization of this representative. The geometric homomorphism
\(\xi:T_C\to T_B\) carries the indicated centre into the child centre.
All parent origins are central translates of a chosen \(e\). For one
corresponding \(e'\) the equality required on the whole parent torus is

\[
 f_{\rm torus}([\,\xi(t),e'\,])=[\,t,e\,].
\]

For each parent root outside type 3 the comparison also requires a
child root outside type 3 whose reflection maps to the parent reflection
under this very change. These requirements isolate the parts of the
particular geometry used here. In vol. 1, III.6.2 (4), p. 381, the
origin spaces are torsors, the map on the centres comes from the torus
quotient and the endoscopic roots for the pinned maximal element are the
norm roots in the absence of \(A_{2n}\) components. The statement only
uses the forward map on centres. Identifying the torus presentation and
reflections at the chosen family representative is a separate hypothesis.

## What the lift gives

Suppose the parent has `FullCentre` and \(p\) is normalized with exceptional
class. The chamber description in `ChamberParametersStatement` gives the
central representative with trivial Weyl cochain. The equations of
`Coordinates.fibres` let a change of origin by a central element be
moved into the torus variable, where \(\xi\) carries it into the child
centre. The shift in `Change.galAct` fixes the resulting parent parameter,
so injectivity of the torus function gives Galois fixedness on the child.
This explains why the statement asks for no equivariance of a chosen
base origin.

At a central origin the generators in `Coordinates.generated` are precisely
the reflections outside type 3, since the field has characteristic zero.
Their comparison and `FullCentre` give surjectivity onto the parent Weyl
group from the child centralizer. Injectivity of `f.weyl` then gives both
the full child centralizer and a bijective Weyl map.

The conclusion supplies a child pair \(q\) with trivial cochain and the
prescribed image, including equality on stable classes. For **every**
\(t\) with `K.q t = .inl j`, `reindex` transports this same pair along
that equality. `Raw` gives membership in `DescentMarking.lifts`, the
central and Weyl properties, and uniqueness of the torus coordinate
among all pairs whose raw image has torus coordinate `p.mu`. Indeed
`K.compatible` compares classes, and every Weyl translate of the parent
torus coordinate equals it. The raw cochain may still require chamber
adjustment.

The index, places and expansion remain fixed. Inclusion in the family,
the comparison itself, child ellipticity and good level, and the
identification of the descended datum in VII.5.2–3 are separate from
this calculation. In particular `Raw` does not assert admissibility or
count a fibre.
