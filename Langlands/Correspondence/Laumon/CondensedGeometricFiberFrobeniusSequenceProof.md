# The Frobenius exact sequence on the geometric fibre

`Langlands.Henniart.Laumon.condensedGeometricFiberFrobeniusSequence` proves
[CondensedGeometricFiberFrobeniusSequenceStatement](CondensedGeometricFiberFrobeniusSequence.md).
For a constructible condensed \(\overline{\mathbf Q}_{\ell}\)-module object
\(M\) on the pro-étale site of a separated finite-type scheme \(X\) over a
finite field of characteristic different from \(\ell\), it identifies \(M\)
with the Frobenius invariants of \(p_*p^*M\), gives epicity of
\(\psi_M-1\), and proves \(p_*\)-acyclicity of \(p^*M\). Here
\(p\colon\bar X\to X\) is the geometric-fibre projection and \(\psi_M\) is
the automorphism transported from the canonical Frobenius structure.

The theorem applies `condensedGeometricFiberFrobeniusSequence_of_inputs` to
the locally finitely presented and open-extension proofs. The
[locally finitely presented input](CondensedFrobeniusSequenceRegularProof.md)
reduces by pro-étale locality to the regular module. In that case the unit
identifies invariant locally finite continuous functions by descent. Epicity
follows by lifting normalized primitives through the \(\ell\)-power
reductions on affine test objects with split geometric fibre. Integral
pushforward acyclicity supplies the third condition.
The [open-extension input](CondensedFrobeniusSequenceOpenExtension.md)
uses integral base change and joint detection of zero by the open subscheme
and its closed complement. The
[constructible dévissage](CondensedGeometricFiberFrobeniusSequenceReduction.md)
uses the closed-pushforward theorem and extension closure along a finite
constructible stratification.
