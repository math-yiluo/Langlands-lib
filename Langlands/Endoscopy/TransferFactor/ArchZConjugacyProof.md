# Conjugacy through a simultaneous z-extension at infinity

`Arch.Weil.zConjugacy` proves [`ZConjugacyStatement`](ArchZExtension.md).
For a fixed simultaneous z-extension and reference pair, compare the
witnessed values at $(h,g)$ and $(h_1,g_1)$ where $h_1=aha^{-1}$ with
$a\in H_1(K)$ and $g_1=b_0gb_0^{-1}$ with $b_0\in G'(F)$. This is the
conjugacy law of Langlands and Shelstad, *On the definition of transfer
factors* (1987), Lemma 4.1.C, PDF p. 29, for the lift prescription of
§4.4, p. 33.

By `zExtensionPointSurjectivity`, choose $b\in G'_1(F)$ above $b_0$.
For a matching lift $x$ of $g$, `conjugate_lift` constructs a matching
lift $bxb^{-1}$ of $g_1$. It uses [`at_lifts`](ArchZProof.md) to obtain
an admissible choice and a conjugator in the cover. Strong regularity
upstairs gives the centralizer bound at the quasi-split image and hence
at $h$. Each $a^{-1}\sigma(a)$ centralizes $h$ because both endoscopic
points are rational. Thus it lies in the endoscopic torus. In `move_torus`,
[`exists_isMaximalTorus_conj`](StronglyRegularConjugate.md) descends the
conjugated inclusion to $F$. With this inclusion the same torus point
represents $h_1$. Multiplying the projected cover conjugator on the right
by $\psi_1(b)^{-1}$ accounts for the change of group point.

In the matched case `at_lifts` realizes both evaluations with these first
lifts, the same reference lift and a common cochain. The result follows
from [`Inner.conjugacy`](ArchInnerConjugacyProof.md). In the absence of a
match for $(h,g)$, any match for $(h_1,g_1)$ would transport back using
$a^{-1}$ and $b^{-1}$, contradicting the hypothesis. Both values therefore
vanish by `zero_of_no_match`.
