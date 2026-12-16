# The orthogonal complement under specialization

`Langlands.Ngo.Support.PolarizedSpecializationStatement` isolates the linear
algebra of Ngô's Lemma 7.7.5. Over a field `F`, let `P` map by `q` to `A` and
by `s` to a finite-dimensional `B`. Let `a` on `A` be a nondegenerate bilinear
form and `b` on `B` an alternating bilinear form. Assume their pullbacks to `P`
coincide. A group `G` acts linearly on `B`, preserving `b` and fixing `s p` for
each `p` in `P`.

For every linear right inverse `β` of `q`, the composite `i = s ∘ β` is
injective. Its range and the right orthogonal to that range are complementary
subspaces of `B`, and the orthogonal is stable under `G`. Indeed, pulling `b`
back along `i` gives `a`. This explains both injectivity and nondegeneracy on
the range. Alternation ensures reflexivity of orthogonality. Invariance of `b`
and pointwise fixation of the range give stability of the orthogonal.

In the geometric application, `P` is the Tate space of the special connected
group. The spaces `A` and `B` come from the special and generic abelian
quotients. The map `q` is the quotient map on Tate spaces and `s` is
specialization followed by the generic quotient map. The specialization of
the polarization and its descent through the affine radicals explain the
pullback identity. On the strict henselization the specialization map takes
values in Galois invariants. Using this lemma for those Tate spaces requires
establishing these geometric compatibilities. The algebra only needs
nondegeneracy on `A` and alternation on `B`.

## Source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.1.4, printed p. 112,
and §7.7, printed pp. 128–130, especially Lemma 7.7.5 and its proof on p. 130.
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
