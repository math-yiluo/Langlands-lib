# Local comparisons for polarized virtual objects

`VirtualDatum.changeForm b` is the composite \(\lambda b\). In the local
comparisons the endomorphism need only give the desired form at the place
under consideration. Taking it to be one recovers the original polarization.

`VirtualDatum.MatchesAway` asks for a single adelic linear isomorphism to
the rational away Tate module and a trivialization of the Tate twist.
The frame respects the left algebra action. In ordinary coordinates the
virtual Frobenius acts on the right by the away entry, since the classical
entry is right multiplication by its inverse. At each place the projected
Weil form along the indicated composite must agree with the given form.
This formulation permits distinct rational representatives of the local
changes while retaining the restricted product requirement on the frame.

`VirtualDieudonne` packages a contravariant realization with the cotangent
comparison and a natural isomorphism for Cartier duals respecting the
Dieudonné operators. Its existence and the crystalline comparison are
substantive inputs to constructing a witness. `virtualTowerMap` restricts
rational morphisms to the actual towers and `pull` applies the rational
contravariant functor. `IsWeilDual` specifies the tower identification by
requiring the represented character to be the intrinsic character at every
finite level and over every test scheme.

`VirtualDatum.MatchesAtP` specializes `IsVirtualFrame` to these towers and
the changed form. Write \(M\) for the integral contravariant module and
\(Q_W\) for the Witt fraction field. The embedding of the degree-\(r\)
field identifies it with the fixed field of \(\sigma^r\), compatibly with
arithmetic Frobenius and the given \(\mathbf Q_p\)-structure. The frame
is linear over this embedding, injective and spanning over \(Q_W\) in the
dual of the rational module. Its action equation uses pullback on \(M\).
For the ordinary twisted entry \(\delta\), `virtualPhi` sends \(x\) to
\(\sigma(x)\delta^{-1}\). The two Frobenius equations impose
\[
 \eta(\Phi x)(Fz)=\sigma(\eta(x)(z)),\qquad
 \eta(\Phi^r x)(\pi^*z)=\eta(x)(z).
\]
Thus the image is in the descended space where \(\pi\Phi^r=1\). This
specifies the period even if a model is initially constructed over a larger
field. To compare pairings, clear a denominator of \(\eta(y)\) to get an
integral functional, carry it to the module of the dual variety by Cartier
duality, pull it back along \(\lambda b\), and evaluate \(\eta(x)\). The
same denominator occurs on the right, with a single nonzero Witt fraction
as similitude factor for the entire form. This allows for the choice of a
basis on the pairing line over the geometric field.

These are derived interfaces for Kottwitz, *Points on some Shimura varieties
over finite fields*, JAMS 5 (1992), §10, printed pp. 402–404 (especially
the dual and descent on p. 403), §14, pp. 418–419 (first two comparisons),
and §18, pp. 439–440 (change of form). The tower presentation uses the
Library's Dieudonné and finite Weil constructions.
`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
