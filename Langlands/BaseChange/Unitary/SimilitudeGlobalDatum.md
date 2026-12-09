# Global realization for regular similitude base change

`SimilitudeStableBaseChangeGlobalDatum` consists of a totally real base, a CM
quadratic extension and a cyclic totally real extension, with an actual central
simple algebra and involution over the CM field. The algebra is division both
before and after cyclic base extension. The signatures are definite at every
real place. The associated groups are the affine similitude scheme, its base
change, and its affine Weil restriction. The scalar map upstairs is the actual
scalar map followed by the unit of Weil restriction.

The datum specifies a quasi-split prescribed place, an unramified finite place
inert in both extensions for the regular elliptic tests, and a CM-split division
place at which the cyclic extension splits. For even degree of the division
algebra the auxiliary split Brauer residue satisfies the parity equation imposed
by the real signatures and the division place. The cyclic extension splits at
that auxiliary place and at every finite non-quasi-split place. Weak approximation
uses the actual finite-place evaluation of principal points over both number
fields. Compactness uses the adelic quotients by the actual positive scalar maps
and rational points.

`SimilitudeStableBaseChangeGlobalRealization` states existence for a local
unramified quadratic field and a local unramified cyclic étale algebra over a
characteristic-zero nonarchimedean local field. The normalized valuation on the
quadratic field and the normalized valuation on each field factor of the cyclic
algebra restrict to the normalized valuation of the base. The cyclic factors use
`UnramifiedEtaleCoordinates`. The construction uses the standard quasi-split
Hermitian adjoint. The base-field isomorphism is topological, the CM comparison
respects the quadratic involution, and the cyclic comparison intertwines the
generator on the entire tensor product. Thus the local integral levels in these
coordinates can be transported together with the local group. The formulation
permits cyclic products and residue characteristic two.

The globalization strategy is in Clozel, *The fundamental lemma for stable base
change* (1990), printed p. 255 and §6.3, printed pp. 292–294, and Labesse, *Fonctions élémentaires
et lemme fondamental pour le changement de base stable* (1990), §6, printed
pp. 528–529. Haines, *The base change fundamental lemma for central elements in
parahoric Hecke algebras*, preprint arXiv:0808.3426v3, §8.1 and footnote 5,
printed p. 44, distinguishes the inert auxiliary place from the completely split
places. The real and split Brauer parity condition is in Clozel,
*Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)* (1991), §2.1, (2.2)–(2.3), printed pp. 102–105. The
algebra and compactness model is in §4, printed pp. 122–126. The character
prescription uses Artin–Tate, *Class Field Theory* (2009), Chapter X, Theorems
1 and 5, printed pp. 75 and 80. For a prescribed dyadic completion one can
choose a second isomorphic dyadic completion and leave it free, so a nonempty
Grunwald–Wang exceptional set has an unprescribed place.
