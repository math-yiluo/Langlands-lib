# Packet assembly for the simple sites of spectral stabilization

`SimpleAssemblyStatement` relates the twisted spectral comparison to the
ordinary discrete spectrum on its simple sites. It is a conditional step
toward Arthur, *The Endoscopic Classification of Representations*, §1.5,
pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5,
pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8). It combines the comparison of
`HeckeFromMWParameters` with `SimpleInputsStatement` and
`LocalAssemblyStatement`.

Assume spectral stabilization, triplet descent, the two assembly input and
local comparison statements, `LocalAssemblyTheorems`, principal matching
and system results, and the constituent and realization statements and laws.
Take comparison data for the twisted diagram and a formula satisfying
induction and separation. The first conclusion is `U.Conclusion`, including
the twisted trace and spectral identities and existence of a comparison.
For **every** such comparison and every parameter datum with the indicated
automorphic model there is a spectral expansion satisfying `AtParameters`.
In particular it uses the same test identification, radius forms and level
coefficients. This single expansion serves all the following simple sites.

Fix the sites, ranks and spectra. Assume the lower degree hypotheses, frames
and local models for the family, and `PrincipalPlaces` at the chosen site.
There are two displays of infinitesimal and outside Hecke character pairs.
The original one uses the occurring pairs and the ordinary model adds the
pairs with nonzero virtual part. The conclusion gives the decomposition for
the original display, equality of the closed parameter fibres on both
displays, and existence of a principal matching.

For each principal matching the conclusion also gives `SiteComparison`.
The endoscopic system is the union of the principal and proper systems.
At each parameter radius the rows are precisely the stable row from the
chosen expansion and the proper rows from `Spectra.proper`. Assume
`HeckeData.Covers` for the finite levels and `LocalInvolutions`. At each
infinite place `a`, assume `G.X.D.CompactAt a`. This requires that replacing
the `a` coordinate of a member of the archimedean compact subgroup by that
of another member gives an element of the same subgroup.
Give a local packet for each linear parameter with `LocalPacket.Transfers`
on the enlarged display, at that parameter's radius and transferred class
and with these rows. There are integrated actions realizing the given local
models. They satisfy `Matches` on the enlarged display for the site's
invariant form. For these same actions, `Assembled` holds on the **original**
display. This includes the two trace series, the isometric equivalence with
the full discrete spectrum, identification of the inverse coordinate ranges
with the original closed fibres, and equivariance for all locally symmetric
Hecke tests.

This result leaves the hypotheses on stabilization, local representations,
transfer, signs and multiplicity data to the application. It does not infer
an individual representative of an outer orbit or a copy count from a
symmetric test.
