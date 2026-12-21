# Supplementary vanishing for character expansions

`SupplementaryTracesStatement` gives a conditional reduction of Arthur, *The endoscopic classification of representations*, Corollary 3.5.3, pp. 163–164, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Proposition 4.3.9, pp. 99–100. It concerns a fixed simple member $e$ and a place $v$. The supplementary sum uses a **fixed finite** set $U$ of local classes, as in the application with finitely many triples. The sources also allow support depending on the Hecke type. The statement does not establish that generality.

## Character data

`TestAction` realizes a continuous group action on a complex Hilbert space and specifies the action of each test by a vectorwise Haar integral, required to be trace class. The group action need not be unitary. `FamilySystem.Expansion` identifies the domain of [the spectral side](../../Endoscopy/Tempered/SupplementaryVanishing.md) with [compatible families](CompatibleFamily.md). For a label $l$ let $j(l)$ be its piece and $e(j(l))$ the corresponding member. `Presents` requires
$$
B_j(X)=\sum_{j(l)=j}c_l\,\operatorname{tr}\pi_l(X_{e(j)}),
\qquad c_l\in\mathbb R_{\ge 0}.
$$
The actions $\pi_l$ are topologically irreducible. `Bounded` requires that a single finite set of labels suffices for all weighted terms when the active coordinates and their Hecke bounds are fixed. This implements the finiteness used before (3.5.10) on p. 161. Repeated representations and repeated coordinates are allowed. In particular a companion may contribute a separate piece. To apply this to a term $\frac18\operatorname{tr}((1-R)I(f))$ with an involution, its minus eigenspace carries a factor $\frac14$. The expansion of that eigenspace into irreducibles is an input.

`FamilySystem.AtPlace` identifies the distinguished test space, its two [slice spaces](PlaceTests.md) and their product, and realizes the local characters as
$$
\Theta_\tau(f_v)=\operatorname{tr}\bigl(R(\tilde r)\pi(f_v)\bigr).
$$
`LiftedTrace` records a finite group with central subgroup $Z$, inverse central character on the operators, and an essential lift as in Arthur §3.5, (3.5.3), and Mok p. 99. The operators commute with the group action. A lift in $Z$ represents a trivial class and is required to be $1$. The assertion assumes finite interpolation of the chosen trace functions on the actual local tests. For symmetric tests the indices should therefore represent distinct normalized classes after outer automorphisms are accounted for. Neither the identification with the local induced representations nor interpolation is derived here.

## Leading equations

The hypothesis `Isolates` abstracts the use of (3.5.10)–(3.5.11) on pp. 162–164. For each $U$ and each global label one must exhibit an `OrbitBlock` containing that label. Each row is a finite linear combination of evaluations on families whose distinguished member is a product $f_v g^v$. The row annihilates each nontrivial supplementary character times an arbitrary function of $g^v$, and each weighted term outside its finite block. Its entries on the unweighted characters inside the block are sums of products of local factors times positive real multiplicities. The order, triangularity, positivity at equal weight and occurrence of a nonzero diagonal product are explicit hypotheses. This permits repeated labels above a localized orbit. Constructing the rows by varying compatible families and proving these properties from standard characters and Paley–Wiener theory remain necessary for an application.

Given [the finite maximality assertion](OrbitSums.md), surjectivity at $e$, agreement of the two member maps, the above expansion, rows and interpolation, the conclusion gives `Embeds` and `SupplementaryVanishing`. In particular, if for all the indicated products
$$
\sum_j B_j(X)=\sum_{\tau\in U}d(\tau,g^v)\Theta_\tau(f_v)
$$
and $d$ vanishes on trivial classes in $U$, each piece vanishes identically and $d$ vanishes on $U$ for all complementary tests. The statement also concludes $c_l=0$ for every label. It does not assume a local classification of the representations in a piece or a scalar identity for their intertwining operators.
