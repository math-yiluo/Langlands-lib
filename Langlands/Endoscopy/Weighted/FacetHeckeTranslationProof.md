# The height of a translation lift

`heckeTranslationHeight` proves `HeckeTranslationHeightStatement` in
`FacetHeckeTranslation`. The pointwise form is
`Inherited.Parabolic.heightVector_translation`. The argument supplies
the translation step in the Hecke calculation of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées* (2009), Proposition 4.5, pp. 1780–1782.

## Detecting the Levi

Let \(d\) carry every position \(v\) to \(v+l\). For an apartment
cocharacter \(\nu\), each \(z=\nu(s)\) translates by some vector
\(c\) according to `ApartmentTranslation.carries`. Invariance of the
pairing under transport ensures that \(v_0-c\) is a position. Thus
\(zdz^{-1}\) carries \(v_0\) to \(v_0+l\), just as \(d\) does.
The whole conjugation orbit is contained in \(dK\), where \(K\) is
the compact base fixer.

Compactness implies algebraic boundedness. Identify \(\mathbb G_m\)
with the split torus on one index and apply
`BoundedTorusOrbits.commute_of_bounded_conjugation_grid` using the
powers of a uniformizer. It follows that \(d\) commutes with every
rational value of \(\nu\). The ground field is infinite, so equality
on rational points gives equality of the cocharacter and its conjugate.
This places \(d\) in the dynamic centralizer of \(\nu\). Applying the
argument to the cocharacter defining the parabolic gives \(d=j(z_0)\)
for a rational Levi point \(z_0\), where \(j\) denotes the Levi inclusion.

## Evaluating the displacement

The Iwahori–Weyl displacement at the base position is \(l\), hence
transport invariant. Choose a positive integer \(m\) clearing the
denominators of \(l\) and descend the integral form \(ml\) to an
apartment cocharacter. A value of this cocharacter at an element of
order \(-1\) translates by \(ml\), and it lifts through \(j\) to
a Levi point \(a\). Induction on powers shows that \(d^m\) also
carries \(v_0\) to \(v_0+ml\). Therefore \(d^m\) and \(j(a)\) are in
the same right \(K\)-coset.

By right invariance of the parabolic height and its restriction to
the Levi, \(z_0^m\) and \(a\) have the same valuation height. Evaluate
on each rational Levi character, use the cocharacter computation in
the Levi chart, and cancel \(m\). This gives the value of \(l\) on
the restricted character. `Chart.eval_flatHeight` identifies those
values with evaluation of the projected displacement. Finally the
Levi transformation law for the parabolic height and injectivity of
evaluation yield the claimed vector identity for every \(x\).
