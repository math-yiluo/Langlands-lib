# The adjoint torus action on the pinned Steinberg group

Let \(G\) be an affine group scheme over a field \(k\) with split pinning
and pinned torus \(T\). The construction takes the Chevalley Lie data
and Chevalley model used by the pinned projections. It uses
`IsAdjointSplitTorusImage` for the supplied adjoint quotient
\(q\colon G\to G_{\mathrm{ad}}\), the split image
\(j\colon T_{\mathrm{ad}}\to G_{\mathrm{ad}}\), and the faithfully flat map
\(\tau\colon T\to T_{\mathrm{ad}}\).

## Descended characters and actions

The kernel of \(\tau\) maps to the full scheme-theoretic center of \(G\).
On the kernel scheme itself, its universal point acts trivially by
conjugation on the root point of coordinate \(1\). Torus equivariance of
the root parametrization and injectivity on its coordinate give
\(\alpha|_{\ker\tau}=1\). Since the two tori are affine, \(\tau\) is
quasi-compact. `FpqcHomDescent.hom` therefore gives
`pinnedAdjointRoot`, the character \(\alpha_{\mathrm{ad}}\) satisfying
\(\tau^*\alpha_{\mathrm{ad}}=\alpha\).

Injectivity of pullback transfers the opposite-root and
commutator-root identities. Evaluating these characters at
\(t\in T_{\mathrm{ad}}(k)\) gives the compatible units
`pinnedAdjointTorusRootCharacters`. The character actions scale each
root generator's parameter by the corresponding unit. Evaluation of
the pullback identity gives the restriction of both
`pinnedSteinbergAdjointTorusAction` and `pinnedTorusDefectAdjointTorusAction`
to the respective actions of \(T(k)\) along \(\tau(k)\).

## Equivariance and universal lifting

For a point \(t\colon U\to T_{\mathrm{ad}}\) on any test scheme, pull
back \(\tau\) along \(t\). Over the resulting faithfully flat cover,
the tautological lift \(s\) to \(T\) maps into \(G\) and its image under
\(q\) equals the pullback of \(j(t)\). The actual inner action of
this adjoint point is then conjugation by the image of \(s\).
Torus equivariance gives the root scaling, and
\(\tau^*\alpha_{\mathrm{ad}}=\alpha\) identifies the scalar with the
pullback of \(\alpha_{\mathrm{ad}}(t)\).
`hom_ext_of_flat_surjective_local_lift` reflects the equality back to
\(U\). This applies to every point in \(T_{\mathrm{ad}}(k)\), including
points without a lift in \(T(k)\).

On rational points, multiplication by the root parameter sign
commutes with this scalar. Agreement on signed root generators then
proves that both pinned projections are equivariant for
`pinnedAdjointTorusPointsAction` on \(G(k)\). These statements hold
over every field in both presentation branches, `one` and `atLeastTwo`.
When the Steinberg projection is a universal central extension,
`liftAut_unique` identifies the Steinberg action with the unique lift
of this inner automorphism.

## Sources

Steinberg's *Lectures on Chevalley Groups*, AMS 2016, Chapter 3,
Lemma 20(c), gives root scaling for coroot points. Lemma 28(d) and the
discussion following Corollary 5 relate centrality to triviality of the
roots and identify the adjoint model by its root lattice. These passages
are on printed pp. 23 and 29–30 (PDF pp. 36 and 42–43). The Lean
construction uses the actual quotient of split tori and applies the
root scaling identity after faithfully flat pullback. Chapter 7,
property (ix), printed p. 49 (PDF p. 62), supplies the uniqueness used
in the universal lifting comparison. Registered as
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
[AMS edition](https://doi.org/10.1090/ulect/066)

Matsumoto's *Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §5,
printed pp. 31–32 (PDF pp. 32–33), describes automorphisms fixing the
split torus that scale the root parameters, with inverse scalars for
opposite roots. Here the scalars are evaluations of the characters
descended along \(\tau\). Registered as
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
[Published article](https://www.numdam.org/item/ASENS_1969_4_2_1_1_0/)
