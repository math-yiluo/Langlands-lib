# Rational conjugates of embeddings of tori with Galois-stable conjugacy class

This module states two propositions and proves nothing. The first is Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Corollary 2.2, printed p. 788, read on rational points. The second is a reduction of `RationalTransferExistenceStatement` (module `Langlands.Stabilization.Elliptic.RationalTransfer`), the existence half of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b). It uses the first proposition in place of the first two steps of `Langlands.Stabilization.Elliptic.RationalTransferSteps`.

The notation is that of `Langlands.Stabilization.Elliptic.RationalTransferSteps`. $F$ is a number field and $\bar F$ is `AlgebraicClosure F`. For a `Choice` $a$ of $G$, $T_a$ is its rational maximal torus and $i_a : T_a \to G$ its inclusion. A subscript $\bar F$ denotes base change along `algebraBaseMap F (AlgebraicClosure F)`. For an isomorphism $f$ between base changes to $\bar F$ of commutative group schemes over $F$ and for $\sigma \in \operatorname{Aut}(\bar F/F)$, $\sigma(f)$ is its Galois conjugate `GaloisConj.iso σ f` (module `Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable`).

The module imports `Langlands.Stabilization.Elliptic.RationalTransferSteps` and `Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable`.

## Twisted torus transfer

`TwistedTorusTransferStatement` has these hypotheses:

- $G$ is quasi-split (`IsQuasiSplit G`), and the derived group of every `Choice` of $G$ is simply connected;
- $a$ is a `Choice` of $G$, and $T$ is a torus over $F$ (`IsTorus T.toGrp`);
- $f : T_{\bar F} \to T_{a,\bar F}$ is an isomorphism over $\bar F$;
- for every $\sigma \in \operatorname{Aut}(\bar F/F)$ there is $g_\sigma \in G(\bar F)$ with `a.IsConjugationComparison (AlgebraicClosure F) a g_σ (f.symm ≪≫ GaloisConj.iso σ f)`. That is, $\operatorname{Int}(g_\sigma) \circ i_{a,\bar F} = i_{a,\bar F} \circ \sigma(f) \circ f^{-1}$ as homomorphisms $T_{a,\bar F} \to G_{\bar F}$.

The conclusion: there is $g \in G(\bar F)$ such that for every $t \in T(F)$ the point $g\, i_a(f(t))\, g^{-1}$ is the base change of a point $\gamma_0 \in G(F)$ (`baseChangeSectionHom`, with $\gamma_0$ in `SectionPoints F G`). One $g$ serves for all $t$. The points $t$ need not be regular.

**Relation to the source.** Kottwitz's Corollary 2.2 concerns a connected reductive quasi-split group $G$ over $F$ and an embedding $\iota : T \to G$ over $\bar F$ of an $F$-torus whose image is a maximal torus. It assumes that $\sigma(\iota)$ is $G(\bar F)$-conjugate to $\iota$ for every $\sigma$. It concludes that some $G(\bar F)$-conjugate of $\iota$ is defined over $F$. Here $\iota = i_a \circ f$. Since $i_a$ is defined over $F$, $\sigma(\iota) = i_a \circ \sigma(f)$. The hypothesis on $g_\sigma$ gives
$$\operatorname{Int}(g_\sigma) \circ \iota = i_a \circ \sigma(f) \circ f^{-1} \circ f = \sigma(\iota),$$
which is Kottwitz's hypothesis. The statement differs from the corollary in three ways:

- The image of $\iota$ is the rational maximal torus $T_a$, and the conjugators $g_\sigma$ are given. Kottwitz reduces to this case in the first line of his proof.
- The conclusion is stated on rational points: $\operatorname{Int}(g) \circ \iota$ takes $T(F)$ into $G(F)$. Kottwitz's conclusion, that $\operatorname{Int}(g) \circ \iota$ is defined over $F$, implies this.
- $F$ is a number field, and the derived groups are simply connected. Kottwitz needs neither. These are the hypotheses of `StronglyRegularStableClassRationalStatement` in `Langlands.Stabilization.Elliptic.RationalTransferSteps`, the setting of §6.10(b) of Kottwitz (1986).

Kottwitz's proof uses his Lemma 2.1 (printed p. 787). Let $T'$ be a maximal $F$-torus of a quasi-split $G$, and let $(w_\sigma)$ be a 1-cocycle of the Galois group in the Weyl group of $T'$. The lemma says that the twist of $G/T'$ by $(w_\sigma)$ has an $F$-rational point. Its proof reduces to $G$ semisimple and simply connected. It then takes a regular element $t$ among the rational points of the twisted torus, which are Zariski dense. The conjugacy class of $t$ is defined over $F$, so by Steinberg (1965), Theorem 9.8, some $g \in G(\bar F)$ has $g t g^{-1} \in G(F)$.

## Reduction of the rational transfer

`RationalTransferExistenceTwistedReductionStatement` asserts that `TwistedTorusTransferStatement`, `RationalCentralizerTorusStatement`, `AdmissibleDescentStatement` and `AdmissibleEllipticStatement` together imply `RationalTransferExistenceStatement`. The last three are steps 3, 4 and 5 of `Langlands.Stabilization.Elliptic.RationalTransferSteps`.

Mathematically the order is as follows. `HasStrongImage` gives a `Choice` $a$, an isomorphism $f : T_{b,\bar F} \to T_{a,\bar F}$ from the torus of the endoscopic `Choice` $b$, and $x$ with `AdmissibleVia M A b a f x`. It also says that the centralizer of $y = i_a(f(t_H))$ in $G_{\bar F}$ is represented by $i_{a,\bar F}$. For each $\sigma$, $\sigma(f)$ is admissible (`AdmissibleVia.galoisConj`, module `Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable`). By `DualModel.compare`, two admissible isomorphisms to $T_{a,\bar F}$ differ by a conjugation: `exists_isConjugationComparison` (module `Langlands.Stabilization.Elliptic.RegularTransferUnique`) gives $g_\sigma$ as required. The torus $T_b$ is a torus by the first clause of `IsMaximalTorus`. So `TwistedTorusTransferStatement`, applied at $t_H$, gives $g$ and $\gamma_0$ with $g y g^{-1} = \gamma_0$. These are the outputs of steps 1 and 2 of `RationalTransferExistenceReductionStatement`, and steps 3, 4 and 5 then finish as there.
