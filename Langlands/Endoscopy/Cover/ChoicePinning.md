# The first two prime factors at a quasi-split choice

`ChoicePinningStatement` concerns Kaletha, *Covers of reductive groups and
functoriality*, §4.1 (4.1.3), Lemma 4.1.6, (4.3.2)–(4.3.3) and the first
two terms in the proof of Proposition 4.5.1, p. 66. It uses the prime
convention of §4.2. The classical choices belong to the inverse datum
$D'$ for $D$, and the discriminant factor is omitted.

Work over a nonarchimedean local field with a separable closure. Use
`TransferFactor.Weil.IsQuasiSplitTransferData` and an admissible
`QuasiSplitChoice` for a strongly regular group element. Assume explicitly
that its torus map is an isomorphism and that the image $\delta$ of its
torus point has $\alpha(\delta)\ne 1$ on the roots outside $H$.

The statement constructs the algebraic extension by $\mu_2$ for these
roots, with exactly the sign inclusion and projection of `DoubleCover`.
There is a unique algebraic χ-character $\theta$ with the specified
product formula and a unique pinning function $P$ on the indicated fibre
extended by zero. The latter uses `HasRootPinning` with the actual
splitting value `deltaI` for $D'$. It belongs to the genuine subspace
of the extension and obeys the same prescription for every admissible
replacement of the $a$-data. At every lift $y$ of $\delta$, $P(y)\ne0$ and
$$
P(y)^{-1}\theta(y)=\texttt{choiceDeltaI}\cdot\texttt{choiceDeltaII}.
$$
The statement is limited to these terms. It makes no identification of
the stable conjugacy factor or the auxiliary third factor.

The classical Langlands–Shelstad transfer-factor modules supply two named
premises. `TransferFactor.ConjugatingIsoMaximalTorusStatement` detects
maximality in $H$, and `TransferFactor.Weil.DeltaIADataChangeStatement`
gives the splitting change law (Langlands–Shelstad, Lemmas 3.2.C–D).
The root cover premises are `ComparisonRootsStatement`,
`DifferenceCoverStatement`, `VerticalCharacterStatement` and
`RootPinningStatement`. Together they identify the change law with a
change of representative on the sign torsor. The available $a$-data also
supply anti-invariant units, allowing surjectivity over the separable
closure without any finite-degree hypothesis.
