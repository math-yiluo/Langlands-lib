# The central character in twisted transfer

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5 and I.1.13 (especially pp. 23–24), attach a character
$\omega$ of $G(F)$ to a class in $H^1(W_F,Z(\widehat G))$.
`CharacterComparisonStatement` compares the construction by
[extension from tori](CharacterExtension.md) with the character relation
in [twisted transfer](../TwistedTransferFactor/Omega.md). The comparison
is derived from the two characterizations by pullback to tori and the
functoriality of the algebraic fundamental group.

Use a characteristic-zero locally compact Hausdorff second countable
topological field $F$ and a continuous homomorphism from a topological
space $W$ with group structure to the absolute Galois group. Take a
torus law $L$ and a transfer-factor pairing family $P$.
`TorusAgreement` means that on every torus the two assignments coincide
for continuous central cocycles. Here `centralCochain` evaluates each
point of the analytic dual as a character of the fundamental group,
forgetting continuity. Fix a family $R$ extending $L$, a connected
reductive $G$ and a continuous central parameter $a$.

* For **any one** z-extension $p:J\to G$, `ContinuousPresentation`
  asks for a torus $T$, a homomorphism $q:J\to T$ and a continuous
  central parameter $b$ of $T$ with $q^*b=p^*a$ and
  $\langle b,-\rangle_P\circ q(F)=\chi\circ p(F)$. This is equivalent
  to $\chi=R_G(a)$. In particular $R_G(a)$ satisfies
  [`CentralPairing.Pairs`](../TwistedTransferFactor/ReductivePairing.md).
* `Pairs` allows arbitrary cocycles in the torus presentations.
  `TorusPullbackAgreement` requires the pullback of the $P$-character
  along $T\to U$ to equal the $L$-character of the restricted cocycle
  whenever that restriction is continuous. Under this condition,
  `Pairs` characterizes $R_G(a)$ uniquely. The statement also deduces
  this condition from `TorusAgreement` and `IsTorusCorrespondence`.
* Suppose $b$ represents $a$ in the [pinned coordinates](PinnedParameters.md)
  and $\omega$ realizes $R$ there. For any matrix representative of
  $a$ in a `CentreChart`, `Omega` holds for $\omega([b])$ in the
  `prime` convention and for $\omega([b])^{-1}$ in `renormalized`.
  Under `TorusPullbackAgreement` each is the unique solution in its
  convention.

The torus laws and their compatibility are hypotheses. The comparison
does not construct the torus Langlands correspondence or identify the
normalization of a separately chosen torus law.
