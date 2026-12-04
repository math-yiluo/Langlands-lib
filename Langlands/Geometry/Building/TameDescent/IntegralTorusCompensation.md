# Compensating automorphisms by integral conjugation

`IntegralTorusCompensationStatement` has the following setting.

- \(R\) is a commutative Henselian local domain with fraction field \(K\)
  and algebraically closed residue field.
- \(H\) is a group over \(K\). The data `D : RelativeComponentModelData R K H`
  supply a smooth affine neutral model of \(H\) with connected fibres and a
  specified identification of its generic fibre with \(H\).
- `T : IntegralTorusData D S i` is an integral torus over \(R\) with a map
  to the neutral model. Its generic fibre is identified with \(S\),
  compatibly with \(i : S \to H\).
- Two hypotheses concern this torus: the integral torus is split, and its
  special-fibre map to the special fibre of the neutral model is a maximal
  torus (`IsMaximalTorus T.specialFibreInclusion`).
- \(\sigma\) is an automorphism of the neutral model and \(\gamma\) an
  automorphism of \(H\), compatible through the generic identification.

The conclusion provides an integral point \(m\) of the neutral model, an
automorphism \(e\) of the integral torus and an automorphism \(f\) of
\(S\). The generic fibre of \(e\) is \(f\). On the generic fibre,
\(\gamma\) followed by conjugation by the image of \(m\) restricts to
\(f\) on \(S\). On the special fibre, \(\sigma\) followed by conjugation
by the reduction of \(m\) restricts to the reduction of \(e\) on the
special fibre of the torus.

Henselian conjugacy supplies an integral section whose conjugation
returns the transported torus to the given one. The resulting map on
the integral torus is an automorphism. The proof records both its generic
and residue equations, with the conjugating section mapped to the
corresponding fibre. The generic and residue torus maps therefore use
the same integral torus automorphism. This simultaneous comparison of the
two fibres is derived.

The lifting of a residue conjugator to an integral one is the analogue of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
8.2.1(2), printed pp. 286–288, as applied in the proof of Proposition
12.4.2, printed p. 446. Kaletha–Prasad §§12.2.3–12.2.5, printed
pp. 440–443, give the neutral-model setting. The fixed-apartment formula
of the corrected Proposition 12.4.1 is the application.
