# Base change of the represented dynamic semidirect product

Let \(b:S'\to S\) be any morphism of schemes and let
\(\chi:\mathbb G_{m,S}\to G\) be a cocharacter of a group scheme. Suppose the
three dynamic subgroup functors have representatives \(P,Z,U\) over \(S\).
`Dynamic.isRepresentedBy_parabolic_baseChange` and
`Dynamic.isRepresentedBy_unipotent_baseChange` identify the pullbacks of
\(P,U\) as representatives for the new cocharacter, alongside
`Dynamic.isRepresentedBy_centralizer_baseChange` for \(Z\). These results
use the base-change equalities of all-test subgroup functors. They apply
to nonreduced test schemes and impose no flatness condition on \(b\).

`Dynamic.centralizerToParabolic_baseChange` proves compatibility of the
inclusion \(Z\to P\) by composing with the representing monomorphism
\(P_{S'}\to G_{S'}\). `Dynamic.multiplication_baseChange` uses the same
cancellation and the pullback law for subgroup multiplication to compare
the maps \((u,z)\mapsto uz\) under the canonical product comparison.

If \(G\to S\) is separated then \(G_{S'}\to S'\) is separated.
`Dynamic.limitGroupHom_baseChange` compares the two maps \(P_{S'}\to Z_{S'}\)
by testing points and composing with \(Z_{S'}\to G_{S'}\). The pullback
point equivalence transports orbit extensions and their limits at zero.
Uniqueness of that limit gives equality. The lemma
`Dynamic.unipotentIsoKernel_inclusion_baseChange` compares the inclusions
of \(U_{S'}\) into \(P_{S'}\) through the kernel of the limit by composing
with \(P_{S'}\to G_{S'}\).

`Dynamic.semidirectProductBaseChangeIso` is the isomorphism
\[
U_{S'}\rtimes Z_{S'}\ \simeq\ (U\rtimes Z)_{S'}
\]
in `Grp (Over S')`. It composes the multiplication isomorphism over
\(S'\) with the inverse of the pulled-back multiplication isomorphism.
`Dynamic.semidirectProductBaseChangeIso_hom_comp` gives the multiplication
square as an equality of group scheme homomorphisms.
`Dynamic.semidirectProductBaseChangeIso_hom` identifies the underlying
scheme map with the canonical product comparison by cancellation against
the pulled-back multiplication isomorphism.

Conrad, *Reductive group schemes* (2014), Theorem 4.1.7(3), printed and PDF
p. 113, gives the semidirect product for a finitely presented affine group
with a \(\mathbb G_m\)-action over a ring. The paragraph after Example
4.1.9, printed and PDF p. 114, states the base-change property of the three
subgroups and the extension to scheme bases. The comparison here uses
those mathematical identities in the cocharacter case with supplied
representatives. Source `conrad-2014-reductive-group-schemes`, SHA-256
`1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.
