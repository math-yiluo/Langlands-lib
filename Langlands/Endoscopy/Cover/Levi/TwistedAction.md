# Twisting the ambient Weil action by the relative Tits representative

`LeviTwistedActionStatement` expresses the pinned action of Kaletha, *On L-embeddings and double covers of tori over local fields*, AJM (2026), §6.2, p. 1280, before Lemma 6.2.1, in common torus coordinates. It isolates the algebraic comparison on complex points. The geometric origin of the root embedding and continuity of the sections are separate questions.

Take split pairings `P` and `R` on the same torus with the same pairing, a root datum embedding carrying simple roots to simple roots, and two actions on these pairings agreeing on characters. Use pinned dual groups `M` and `G` with sections `s` and `t` and the respective `TwistData` for the common torus action. Let `h` carry torus points and normalized simple-root points of `M` to their prescribed points of `G`.

There is an injective Weyl group homomorphism `E` preserving character and cocharacter maps. For each `w`, set

\[
v=E(\omega_M(w))^{-1}\omega_G(w),\qquad n=\operatorname{tits}_G(v).
\]

The Weyl factorization lifts without a torus correction, so that
\(h(\operatorname{lift}_M(w))n=\operatorname{lift}_G(w)\).
The pair \((n t(w),w)\) belongs to the ambient matrix L-group. If \(s(w)d=d's(w)\) in the smaller matrix group, then
\[
(n t(w))h(d)=h(d')(n t(w)).
\]
Thus the action twisted by the relative Tits representative realizes the pinned action through the inclusion. The quantification over a group `W` mapping to the splitting-field automorphisms allows the Weil group specialization.
