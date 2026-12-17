# Alternating pairings on geometric fibres

`Langlands.AlgebraicGeometry.condensedQbarPairing` proves
[`CondensedQbarPairingStatement`](CondensedQbarPairing.md).
Let \(L=\overline{\mathbf Q}_\ell\) for a prime \(\ell\), and let \(X\)
be a scheme with Noetherian underlying space. Write \(R\) for the
condensed coefficient sheaf and also for its regular module. Fix an
internal \(R\)-module \(M\) and a natural biadditive pairing \(b\) of its
sections with values in \(R\). Assume `IsAlternatingCoefficientPairing`.

## A pairing on germs

Write \(F_x\) for the geometric fibre at \(x\) and \(g^M_{x,a}\) for
`condensedQbarGerm` on sections of \(M\) over \(U\) at a lift
\(a\in\Phi_x(U)\). The lemma `compare` applies
[`proEtaleGeometricEvaluation`](ProEtaleGeometricEvaluationProof.md) to
abelian groups and composes with `geometricFiberForgetIso`. This identifies
the stalk of the underlying sheaf with the additive group of \(F_x(M)\),
taking each stalk map to \(g^M_{x,a}\). The comparison is natural in
\(M\), so germs commute with module morphisms (`germ_map`). Filteredness
of the stalk colimit gives `toPresheafFiber_jointly_surjective₂`.
Thus `represent` expresses any two vectors in \(F_x(M)\) as germs at a
**single** lift \(a\) on a common neighbourhood \(U\).

Let \(S\) denote the presheaf stalk functor at \(\Phi_x\), and write
\(P,Q\) for the underlying presheaves of \(M,R\). In `stalk_tensor` the
pairing on stalks is the composite
\[
 S(P)\otimes_{\mathbf Z} S(P)
   \xrightarrow{\mu} S(P\otimes_{\mathbf Z} P)
   \xrightarrow{S(b)} S(Q).
\]
The tensor product inside \(S\) is pointwise. By
`tensorHom_comp_toPresheafFiber_μ`, applying \(\mu\) to two germs at
\(a\) gives the germ of the tensor there. Naturality then applies \(b_U\)
before passing to the stalk. Transport this composite through `compare`
and apply the linear coordinates \(c_x:F_x(R)\simeq L\) given by
`fiberRegularCoordinates`. Evaluating on pure tensors gives a biadditive
function \(B_x\) satisfying
\[
 B_x(g^M_{x,a}m,g^M_{x,a}n)
   = c_x\bigl(g^R_{x,a}(b_U(m\otimes n))\bigr).
\]
This is the formula of `raw_coeff`. The right side is `coefficientGermValue`
of the paired section. Constructing the map on the tensor product first
makes the value independent of the chosen representatives.

## Bilinearity, uniqueness and alternation

For a continuous coefficient function \(h\) valued in a finite intermediate
field, write \(h_M\) for its action on sections. By `germ_map` and
[`condensedQbarFiberScalars`](CondensedQbarFiberScalarsProof.md),
\(g^M_{x,a}(h_M m)=h(x)g^M_{x,a}(m)\). The same identity for \(R\)
survives application of \(c_x\). Given \(r\in L\), the field
\(\mathbf Q_\ell(r)\) is finite over \(\mathbf Q_\ell\) by algebraicity,
so the constant function \(h=r\) is allowed. Represent both vectors at
one lift. The two scalar identities for \(b_U\) move the action from
either input to the coefficient section, proving homogeneity in both
variables. `LinearMap.mk₂` now gives an \(L\)-bilinear form.

Every pair has such representatives, so the germ formula determines the
form by extensionality in both variables. For a single vector use the
same representative twice. Alternation of \(b_U\) gives the zero section,
whose germ has coordinate zero.

## Transport

For \(f:\Phi_s\to\Phi_t\) the map of lifts goes from \(\Phi_t(U)\) to
\(\Phi_s(U)\). Suppose \(\alpha:F_t\to F_s\) is a natural linear
transformation transporting germs along \(f\). It sends \(g^M_{t,a}m\)
to \(g^M_{s,f_U(a)}m\). On the regular module,
[`condensedQbarSpecializationUnit`](CondensedQbarSpecializationUnitProof.md)
gives \(c_s\circ\alpha_R=c_t\). Applying this equality to the germ of
\(b_U(m\otimes n)\) proves `move_value`. The germ formulas at the two
lifts therefore give
\[
 B_s(\alpha_M v,\alpha_M w)=B_t(v,w)
 \qquad (v,w\in F_t(M)).
\]

This proves the compatibility used at the start of the proof of Lemma 7.7.5
(p. 130) in Ngô, *Le lemme fondamental pour les algèbres de Lie*, for a
base carrying the pairing and a given transport. The local polarization
of §7.1.4 (pp. 111–112) also prescribes the radical on Tate modules.
That geometric condition and the subsequent injectivity argument are
separate from the compatibility proved here.
