# Omitting a set of simple sites from the stable sum

The discrete decompositions of Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5),
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8), are
specific to a target. This derived criterion uses the positive character
argument of the Library's `HeckeProductBlocks` and `HeckePositive` to
separate several sites at a parameter that can contribute elsewhere.

Fix a simple family `J`, a linear parameter `ψ` and a set `D` of omitted
indices, all simple. The full family identity uses class parts `A` on
the original space and the stable class parts at the radius of `ψ` on
the endoscopic spaces. `RemainingForms` asks that for every compatible
family there be a matching source test whose value at the class of `ψ`
equals the stable sum with the sites in `D` omitted. The other simple
sites and all product sites retain their original coefficients and forms.
This second transfer identity is an independent hypothesis.

`SiteLocalizations` requires a choice of irreducible models of the entire
selected expansion. Only for a selected index over `D` must there be a
regular localization in which that index is active. `OmittedSitesStatement`
also assumes spectral frames, trace class on these fibres, and equality
of stable form and discrete trace on symmetric tests at each omitted site.
The last premise requires control of any proper contributions there.

The conclusion is that at every omitted site the selected set is empty
and the discrete trace form vanishes on the full test space. There is no
vanishing conclusion for the other sites, even when an orbit block used
for detection meets both sets of sites.
