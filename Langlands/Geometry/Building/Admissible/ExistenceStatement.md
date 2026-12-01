# Existence of admissible embeddings over a local field (KP Corollary 14.7.3)

This module states `Langlands.Geometry.Building.AdmissibleEmbeddingExistenceStatement` for the
buildings of a valid KP building assignment satisfying unramified descent. It states the result
and does not prove it.

## Statement

Let `𝔅` be a KP building assignment with `𝔅.IsValid` whose datum for every connected reductive
group over every nonarchimedean local field (in the universe `u`) satisfies unramified descent,
`KPBuildingDatum.SatisfiesUnramifiedDescent` (KP Axiom 4.1.27, in the Library's form). For every
nonarchimedean local field `F` and every closed immersion `e : G ⟶ H` (`IsClosedSubgroup e`) of
connected reductive groups over `F`, there is an `e`-admissible map
`B̃(G) → B̃(H)` (`IsAdmissibleEnlargedMap`) between the assignment's enlarged buildings.

## Relation to the source

KP Corollary 14.7.3 (printed p.505): "If there exists an admissible embedding
`B̃(G_K) → B̃(H_K)`, then there exists an admissible embedding `B̃(G) → B̃(H)`", proved from
Corollary 14.7.2 (Galois-equivariant embeddings), Proposition 14.7.1 (the space of admissible
embeddings is a complete CAT(0) space on which the Galois group acts with finite orbits) and the
identities `B̃(G) = B̃(G_K)^{Gal(K/k)}` of §9.5. Over the maximal unramified extension `K`, which is
strictly Henselian, §14.8 proves that adapted pairs exist (Proposition 14.8.4), and Proposition
14.6.1 turns an adapted pair into an admissible embedding. Together these give the existence of
admissible embeddings over `F`, as KP state at the start of §14.8 and of Chapter 14 ("What we
will show is that an `f`-admissible map always exists").

The hypothesis of unramified descent supplies, in the Library, the identification of the
building of `G` over `F` with the Galois-fixed points of a building over `K = F^ur` that the
descent of §14.7 needs. The Library theorem `bruhatTitsCompletionCertificate`
(`BruhatTitsCompletionCertificateStatement`) proves that a valid assignment all of whose data
satisfy unramified descent exists, so the hypotheses can be met. No tameness, splitting or residue-characteristic hypothesis is made.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Chapter 14 introduction (printed p.490), Proposition 14.7.1, Corollaries 14.7.2 and 14.7.3
(printed pp.504–505 / PDF pp.535–536), §14.8 and Proposition 14.8.4 (printed pp.505–508),
Proposition 14.6.1 (printed p.502), §9.5, Corollary 1.1.19 and Proposition 1.1.20 (printed p.7;
the corrections of 1 November 2024, PDF pp.1–3, revise the proof of Proposition 1.1.20; the
Library proves Proposition 1.1.20 by a midpoint argument as
`Langlands.Geometry.Metric.KP.nearestPointProjection`).
The corrections, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to Chapter 14.
