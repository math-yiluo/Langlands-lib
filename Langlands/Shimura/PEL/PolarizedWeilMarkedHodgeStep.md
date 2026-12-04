# Hodge steps of residue-marked polarized lifts

Let \(R\) be a commutative local Artinian \(\mathbb Q\)-algebra and \(I\subset R\)
an ideal with \(I^2=0\), \(\mathfrak m_R I=0\) and \(R/I\) local. Let
\(b\colon T\to\operatorname{Spec}R\) be a morphism from a quasi-separated scheme
with an isomorphism \(i\colon\operatorname{Spec}(R/I)\cong T\) such that
\(b\circ i\) is the quotient map `quotientBaseMap I`. Fix a polarized rational
action \(Y\) over \(T\) and a reference abelian scheme \(A\) over \(R\) with a
finite affine cover \(U\), a dual witness \(W\) of its reduction \(A_0\), and an
isomorphism \(j\colon A_0\cong i^*Y\). The reduction \(A_0\) then carries the
polarized action \(Z\) transported from \(Y\) through \(j\) and \(W\). The pairing
on the first de Rham cohomology of \(A\) is the one supplied by a perfect,
Hodge-compatible Poincaré tensor family with the polarization swap and
integral marking identities, applied to the polarization of \(Z\).
`PolarizedHodgeSteps` (from `PolarizedWeilMarkedHodgeRealization`) is the type of
complemented lifts of the reference Hodge step which are equal to their
annihilator for this pairing and invariant under the action of \(Z\).

A residue marking of a polarized lift \(X\) over \(R\) is a rational isomorphism
\(e\) from the base change of \(X\) along \(b\) to the abelian scheme of \(Y\).
`polarizedReferenceMarkEquiv` turns \(e\) into a rational isomorphism of the two
reductions over \(R/I\).

## Main declarations

- `polarizedHodgeStepOfResidueMark` takes a lift \(X\), a finite affine cover
  \(V\) of \(X\), a dual witness for the base change of \(X\) along \(b\), and a
  residue marking \(e\). It assumes that \(e\) pulls the polarization of \(Y\)
  back to a nonzero rational multiple \(r\) of the pulled-back polarization of
  \(X\), and that \(e\) intertwines the two actions. Its value is the marked
  Hodge step `markedHodgeF1 hI V U (polarizedReferenceMarkEquiv … e)`.
  Self-annihilation follows from `markedHodgeF1_selfOrthogonal_of_rationalSimilitude`
  after `polarizedReferenceMarkEquiv_multiple_iff` moves the multiplier equation
  to \(R/I\). Invariance follows from `markedHodgeF1Stable_of_liftedEndomorphism`
  after `polarizedReferenceMarkEquiv_intertwines_iff` moves the equivariance to
  \(R/I\).
- `polarizedHodgeStepOfResidueMark_val` records that the underlying submodule is
  this marked Hodge step. It holds by definition.
- `exists_residueMark_of_polarizedLift` is the converse for an integral marking.
  Suppose an isomorphism \(m\colon X_0\cong A_0\) of reductions intertwines the
  action of \(X\) with that of \(Z\). Suppose also that it carries the reduced
  polarization of \(X\) to the polarization of \(Z\). Then there is a residue
  marking \(g\) with `polarizedReferenceMarkEquiv … g` equal to the
  rationalization of \(m\). This \(g\) is equivariant and has multiplier \(1\)
  for any chosen dual witness. This statement needs neither the local nor the
  Artinian hypothesis on \(R\).
- `exists_residueMark_of_polarizedHodgeStep` takes an element \(L\) of
  `PolarizedHodgeSteps` and a choice of dual witnesses for the base changes along
  \(b\). It gives a polarized lift \(X\), a finite affine cover \(V\) and a
  residue marking \(g\). The marking \(g\) is equivariant with multiplier \(1\),
  and the marked Hodge step of \(g\) is the submodule of \(L\). The proof
  realizes \(L\) by `exists_polarizedLift_of_hodgeStep` with an integral marking.
  It then applies `exists_residueMark_of_polarizedLift` to that marking.
- `quotientPresentationIso_comp` describes the quotient presentation of a surjection \(\varphi\colon R'\to R\): the
  presentation \(\operatorname{Spec}(R'/\ker\varphi)\cong\operatorname{Spec}R\)
  followed by \(\operatorname{Spec}\varphi\) is `quotientBaseMap (RingHom.ker φ)`.

## Lean notes

The quotient ring \(R/I\) in the source of \(i\) is written with the local
notation `Rq[R, I]`. It names the instance path of `Ideal.Quotient.mk`, namely
`Ideal.instHasQuotient` through `CommRing.toRing`. Its spectrum is then
syntactically the source of `quotientBaseMap I`. With the instance path that
`R ⧸ I` elaborates to in a commutative context, the multiplier criterion must
unify two different instance paths, and this unification is expensive.

The last theorem first restates the realization data as explicitly typed
hypotheses. It then concludes by eliminating the existential in term mode.

## Sources

Kai-Wen Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
revision of 14 March 2021. Propositions 2.1.6.8 and 2.1.6.9, printed p. 136
(PDF p. 164), give the Hodge realization of a lift and the comparison of
morphisms between lifts. The endomorphism and polarization conditions on
deformations are those of Corollary 2.2.4.8, printed p. 157 (PDF p. 185).
