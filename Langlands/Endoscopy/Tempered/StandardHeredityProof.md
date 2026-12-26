# Identifying the subgroup and testing the Levi character

`standardHeredity` proves `StandardHeredityStatement` by combining
rational Weyl transport with generation by positive root groups. The
three paragraphs below prove the three conclusions of the statement in
order.

**An aligned point exists.** Take the finite Coxeter realization from
`relativeWeylCoxeter` and let \(J\) consist of the simple roots with
zero pairing against \(\zeta\). Dominance gives strict positivity on
the remaining simple roots, so \(\zeta\) is standard for \(J\). Lift
`longestRep` for \(J\) to a rational normalizer point \(w\). The
opposite cocharacter transport lemma
`isStandardCocharacter_associatedOppositeCocharacter` makes
\(-w^{-1}\zeta\) (the cocharacter `associatedOppositeCocharacter`)
standard for the associated subset, and
`weylAction_image_associatedStandardFamily` shows that the Weyl action
of \(w\) takes that subset onto \(J\). This is `Aligned`.

**The root test.** Let \(\psi,\varphi\) be characters of \(V=U\cap M\)
satisfying `RootAgreement`. Let \(B\) be the image in \(M\) of their
equalizer. Take the inverse image of \(B\) under the Levi projection of
\(P=MN\) and view it as a subgroup \(Q\) of \(G(k)\). Its intersection
with \(M\) is \(B\) and it contains \(N\). The aligned point found
above makes \(\zeta\) standard for a set of simple roots, so every
indivisible positive root pairs nonnegatively with \(\zeta\). At zero
pairing the root group centralizes \(\zeta\) and lies in \(U\), so
the assumed agreement puts it in \(B\). At positive pairing the root
group lies in \(N\). Thus every factor of the ordered root product for
\(U\) from `dynamicRootOrderedProduct` lies in \(Q\). Applying
`range_le_of_orderedProductIso` at the base point scheme yields
\(U\subseteq Q\). Now \(V\subseteq B\), which gives \(\psi=\varphi\) by
injectivity of the inclusion.

**Transport and the induced cells.** For any aligned \(w\), apply the
conjugation criterion for standard unipotents inside corresponding
Levis, `mem_standardParabolic_unipotent_inv_conj_iff_of_character_images`,
with both smaller simple-root sets empty. Realize the target standard
Levi as the dynamic centralizer of \(\zeta\) and the two minimal
unipotents as the dynamic radical for \(\nu\). Evaluation on rational
points gives
\[
  m\in U\quad\Longleftrightarrow\quad w^{-1}mw\in U
  \qquad(m\in M).
\]
Consequently `standardPart` equals `RationalHeredity.part` of \(M\),
\(U\) and \(w\). Take \(r\) to be `RationalHeredity.back` on this
transported subgroup, which is inverse conjugation by \(w\), and apply
`rationalHeredity`. Its dominance hypothesis on
\(-w^{-1}\zeta\) holds because a cocharacter standard for a set of
simple roots pairs nonnegatively with every positive root.
