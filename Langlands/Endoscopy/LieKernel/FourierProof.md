# Fourier transform on rational Lie algebra tests (proof)

The module `Langlands.Endoscopy.LieKernel.FourierProof` proves
`Langlands.Endoscopy.LieKernel.FourierStatement` (module
`Langlands.Endoscopy.LieKernel.Fourier`) as the theorem
`Langlands.Endoscopy.LieKernel.fourier`. It is the pair of
`FourierProof.selfDualChange : SelfDualChangeStatement` and
`FourierProof.testFourier : TestFourierStatement`, in the universe `u` of the
statement.

## Notation

$F$ is a nonarchimedean local field and $|\cdot|_F$ is
`LocalField.residueNormalizedAbsoluteValue F`. For a bicharacter $e$ of $V$ and a
measure $m$ on $V$, the Fourier transform is
$\mathcal F_{m,e}\varphi(x)=\int e(x,y)\varphi(y)\,dm(y)$ (`bicharacterFourier`).
For a self-dual bicharacter $e$, `selfDualMeasure e` is an additive Haar measure
with $\mathcal F\mathcal F\varphi=\varphi(-\cdot)$ for every Schwartz–Bruhat
function $\varphi$. `eq_selfDualMeasure_iff` says that it is the only additive Haar
measure with this property.

## Change of variables

`FourierProof.integral_comp_linearEquiv`. Let $m$ be an additive Haar measure on a
finite-dimensional $F$-space $V$ with its module topology and Borel sets, and let
$T$ be a linear automorphism. Then

$$
\int h(Ty)\,dm(y)=|\det T|_F^{-1}\int h\,dm .
$$

For the module topology $T$ is a homeomorphism (`linearEquivToContinuousAddEquiv`),
hence a measurable embedding, so the left side is the integral of $h$ against the
image measure $m\circ T^{-1}$. By `map_linearEquiv_addHaar` this image is
$(\texttt{distribHaarChar}\,F\,(\det T))^{-1}m$, and
`HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue` identifies
the modulus with $|\det T|_F$.

## Square-root determinant formula

1. `FourierProof.bicharacterFourier_ofReal_smul`. If $e'(x,y)=e(\tau x,y)$ and
   $c\ge 0$, then
   $\mathcal F_{cm,e'}\varphi(x)=c\,\mathcal F_{m,e}\varphi(\tau x)$, by
   `integral_smul_measure`.
2. `FourierProof.bicharacterFourier_bicharacterFourier_change`. Let $e,e'$ be
   symmetric and let $\tau$ be a linear automorphism with $e'(x,y)=e(x,\tau y)$. Put
   $d=|\det\tau|_F>0$ and $c=\sqrt d$. Let $m$ be an additive Haar measure that
   satisfies Fourier inversion for $e$. The two symmetries give
   $e(x,\tau y)=e'(x,y)=e'(y,x)=e(y,\tau x)=e(\tau x,y)$. Hence
   $\mathcal F_{cm,e'}\varphi=c\,(\mathcal F_{m,e}\varphi)\circ\tau$ by step 1, and
   $$
   \mathcal F_{cm,e'}\mathcal F_{cm,e'}\varphi(x)
   =c^2\int e(x,\tau y)\,\mathcal F_{m,e}\varphi(\tau y)\,dm(y)
   =c^2d^{-1}\,\mathcal F_{m,e}\mathcal F_{m,e}\varphi(x)=\varphi(-x),
   $$
   by the change of variables for $\tau$, $c^2=d$ and inversion for $m$.
3. `FourierProof.selfDualMeasure_change`. For self-dual $e,e'$ on a locally compact,
   second-countable topological group with a compact open exhaustion,
   $$
   \texttt{selfDualMeasure}\,e'=\sqrt{|\det\tau|_F}\cdot\texttt{selfDualMeasure}\,e .
   $$
   The right side is an additive Haar measure (`Measure.IsAddHaarMeasure.smul`). It
   satisfies Fourier inversion for $e'$ by step 2 with $m$ the self-dual measure of
   $e$, which satisfies inversion by
   `bicharacterFourier_bicharacterFourier_selfDualMeasure`. Uniqueness
   (`eq_selfDualMeasure_iff`) gives the equality.
4. `FourierProof.selfDualChange`. For pairings, $e=\psi(B(\cdot,\cdot))$ and
   $e'=\psi'(B'(\cdot,\cdot))$ are self-dual by
   `isSelfDualBicharacter_pairingCharacter`. The hypothesis of
   `SelfDualChangeStatement` is $e'(x,y)=e(x,\tau y)$. The module topology of a
   finite-dimensional space supplies the topological hypotheses of step 3
   (`IsModuleTopology.isTopologicalAddGroup`,
   `locallyCompactSpace_of_finiteDimensional`,
   `secondCountableTopology_of_finiteDimensional`,
   `compactOpenExhaustion_of_finiteDimensional`).

## Test identities

`FourierProof.testFourier`. Fix kernel data `P` with form $B$, put
$e=\psi(B(\cdot,\cdot))$ and $dX=$ `P.dx` $=$ `selfDualMeasure e`. By the definition
of `Kernel.hat`, $\widehat f(x)=\int\psi(B(x,y))f(y)\,dX(y)$.

1. `P.dx` is additive Haar by `isAddHaarMeasure_selfDualMeasure`.
2. The pointwise integral is this definition together with $B(x,y)=B(y,x)$.
3. Inversion is `bicharacterFourier_bicharacterFourier_selfDualMeasure`.
4. Dilation. Let $S$ be multiplication by $s$ (`LinearEquiv.smulOfUnit`). Then
   $\det S=s^n$ with $n=\dim_F\mathfrak g$, by `LinearMap.det_smul`. The pullback
   $h=f\circ S^{-1}$ is a test (`Hecke.TestFunction.pullback` along the homeomorphism
   $S^{-1}$). The change of variables for $S$, applied to
   $y\mapsto\psi(B(x,y))f(s^{-1}y)$, gives
   $\int\psi(B(x,sz))f(z)\,dX(z)=|s|_F^{-n}\,\widehat h(x)$. Bilinearity gives
   $B(x,sz)=B(sx,z)$, so $\widehat h(x)=|s|_F^n\widehat f(sx)$.
5. Adjoint transport. Let $A=\operatorname{Ad}(g)$, the linear equivalence underlying
   `RationalLie.conjugation G g`. The invariance $B(gx,gy)=B(x,y)$ and
   `map_selfDualMeasure_pairing_of_modulus_eq_one`, with $A$ and the identity in the
   second slot, give `P.dx.map (g • ·) = P.dx`. The pullback $h=f\circ A^{-1}$ is a
   test. Integrating against the image measure,
   $\widehat h(x)=\int\psi(B(x,gz))f(z)\,dX(z)=\int\psi(B(g^{-1}x,z))f(z)\,dX(z)
   =\widehat f(g^{-1}x)$, again by invariance.
6. Change of pairing. For kernel data `Q` with character $\psi'$ and form $B'$ such
   that $\psi'(B'(x,y))=\psi(B(x,\tau y))$, `FourierProof.selfDualChange` gives
   `Q.dx` $=\sqrt{|\det\tau|_F}\,$`P.dx`. The symmetries of $B$ and $B'$ give
   $\psi'(B'(x,y))=\psi(B(\tau x,y))$, so
   $\widehat f\,'(x)=\sqrt{|\det\tau|_F}\,\widehat f(\tau x)$ by step 1 of the previous
   section.

The proof does not use the hypothesis `CharZero F`, which is part of the statement.
The statement page cites Waldspurger, *Le lemme fondamental implique le
transfert* (1997), §1.1, p. 154 for the self-dual measure and the proof of Lemma 3.2,
p. 163 for the change of form. The proof here is the change of variables above
together with the uniqueness of the self-dual measure.
