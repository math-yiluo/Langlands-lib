# A uniform congruence condition on an affine base

`CongruenceLift.affine_lift` is the scheme version of the denominator lemma
in `Langlands.Ngo.Hitchin.PicardModel.CongruenceLift`. Let $J\to K$ be a morphism of affine schemes over
$\operatorname{Spec} R$ for a domain $R$, with $J$ flat and of finite type
over $R$. Assume bijectivity on points of all tests mapping into $D(r)$,
where $r\ne 0$. For some $n$, any point on a flat affine test agreeing with
an image point over the closed mark $V(r^n)$ lifts uniquely.

Here `Agree` tests equality after all maps into the test scheme whose
structure morphism factors through the mark. The proof applies it to the
pullback of the mark. `quotientTestIso_hom_projection` identifies this map
on coordinates with quotient by the extended ideal. Thus equality yields
the divisibility condition in the denominator lemma. Full faithfulness of
relative spectrum translates the open hypothesis to algebras. Naturality
of the affine coordinate isomorphism converts the unique algebra map back
to a unique morphism of schemes over the base.
