# The paired self-intertwiner fixes every generic summand

`Langlands.Endoscopy.Tempered.selfMapFixesGeneric` proves
`SelfMapFixesGenericStatement`. This is the algebraic step in the generic
action argument for Theorem D.2.1 of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin (arXiv:2410.13504v3, Appendix D.2). The functional equation
corresponding to Theorem 1.8.1(1) is a hypothesis.

Apply `fixesGenericOfWhittaker` to the given splittings and the family of
self-maps. It remains to exhibit a preserved nonzero functional at each
index \(b\) where the space of \((U,\chi)\)-functionals is nontrivial.
Take the supplied functionals \(\Omega\) and \(\Omega_w\) on the original
and Weyl-translated induced representations. The self-map applies \(R_b\)
first, then the induced map \(P(A_b)\) of the Levi equivalence.
`Lift.selfMap_preserves` combines the two given identities to obtain

\[
  \Omega\circ P(A_b)\circ R_b
   = \Omega_w\circ R_b
   = \Omega .
\]

The witness \(\Omega\) is nonzero by hypothesis. Together with the given
dimension-one condition this proves that the self-map acts as the identity
on each generic summand.
