# Level matching and comparison of spectral and compact types

Fix a real reductive group of inner type with its Borel structure and Haar measure, a topological twisted space with a base point, and a continuous unitary character. Use `Tests.smooth` and a finite family of `LeviSection`s. For each Levi $a$ let $C_a$ give the original coordinates, local character blocks and their ambient labels. Let $D_a$ be a second basis for these blocks, indexed by the elliptic indices $j$ of the section. Assume that each map from local to ambient labels has finite fibres.

Fix an increasing exhaustion $E_n$ of compact types up to equivalence and occurrence levels $s_a(j)$ in the sense of `LeviSection.HasLevels`. Thus $s_a(j)\le n$ exactly when a type in $E_n$ occurs in one of the iterated induction models at $j$. For a linear transform $\Phi$ into the Paley–Wiener families, assume that evaluation on each $D_a(j)$ at any imaginary parameter is in the span of `IsTraceOf` characters for the models at $j$. These characters allow height twists and injective intertwining maps of the ordinary compact actions into the models.

`MatchesLevels` requires that for every $n$ and smooth test $f$ there is one smooth test $g$ with left types in $E_n$ matching the $D_a(j)$ evaluations of $f$ at all imaginary parameters for all $a,j$ with $s_a(j)=n$. It places no restriction on the right types or on the other levels of $g$.

Under these hypotheses `LeviInterpolationStatement` asserts the following.

* The spectrum of imaginary evaluations in the second bases, labelled by $s_a(j)$, has `Interpolation` data with prescribed left sets $E_n$.
* There is a `SupportLink` between this spectrum and the original coordinates at all complex parameters labelled by ambient type.
* For the latter spectrum, any finite two-sided compact type bound implies a uniform finite spectral type bound. Conversely, for every finite spectral type bound there is a finite two-sided compact type bound such that every test with that spectral support has a representative satisfying the compact bound and giving the same transform.

This conditional form of Mœglin–Waldspurger, volume 1, IV.3.4 (1)–(2), adapts the induction in Delorme–Mezo, §7, Proposition 4 and (7.11), pp. 365–367. Grouping all newly occurring indices into one level puts simultaneous matching on that level into the hypotheses. Compact averaging supplies a right bound, and occurrence prevents a correction from creating higher levels. The statement concerns transforms of tests and makes no surjectivity assertion onto the space of Weyl-invariant families.
