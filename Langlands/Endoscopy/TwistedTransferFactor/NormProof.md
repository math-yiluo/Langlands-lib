# Proof of the norm correspondence in a fixed diagram

`Langlands.Endoscopy.TwistedTransferFactor.normClasses` proves [NormStatement](Norm.md): the geometric class assertion `GeometricNormStatement` (proved as `geometricNorm`) and the description of rational fibers for a fixed Weyl-compatible norm chart.

## Hypotheses used

In the geometric part, $K$ is algebraically closed of characteristic zero, $G$ and $H$ are affine group schemes over $K$ with automorphisms $\theta$ and $\beta$, and $N$ is a [norm chart](../SimultaneousTransfer/GeometricNorm.md) satisfying `WeylCompatibility`. The proof uses the following data of $N$: the split pinnings $P$ of $G$ and $Q$ of $H$ with tori $T$ and $T_H$; the origin $e\in G(K)$ with an automorphism $a$ of $P$ whose underlying automorphism of $G$ is $\operatorname{Int}(e)\theta$ (`pinned`); the origin $e'\in H(K)$ with $\operatorname{Int}(e')\beta=1$ (`central`); and the torus morphism $\xi\colon T\to T_H$, surjective on $K$-points (`onto`). Write $p^x=x^{-1}p\theta(x)$ on $G$ and $\gamma^y=y^{-1}\gamma\beta(y)$ on $H$, suppress the torus inclusions, and recall that $p\in$ `classImage N γH` means $p=(te)^x$ and $\gamma_H=(\xi(t)e')^y$ for some $t\in T(K)$, $x\in G(K)$, $y\in H(K)$.

In the rational part, $F$ is a field of characteristic zero, $G,H$ are affine group schemes over $F$ with automorphisms $\theta,\beta$, and $N$ is a Weyl-compatible norm chart for the scalar extensions $\theta_{\bar F},\beta_{\bar F}$ along `toAlgebraicClosure F` to the algebraic closure $\bar F$. The geometric part is applied over $\bar F$, which is algebraically closed of characteristic zero.

## Geometry

**Conjugation invariance.** From $(p^x)^z=p^{xz}$ one may change the conjugating point on either side of the defining relation. `classImage_conj` shows that the class image of $\gamma_H^y$ equals that of $\gamma_H$, and `conj_mem_classImage` that the class image is stable under twisted conjugation in $G$.

**Domain.** The pinning $Q$ is preserved by $\operatorname{Int}(e')\beta=1$, so [torus reduction](SetupProof.md) applies on $H$ with the identity automorphism of $Q$ (`SplitPinning.Iso.refl`): $\gamma_H$ satisfies `PreservesPair β` exactly when $\gamma_H=(ue')^y$ with $u\in T_H(K)$. A match supplies such a presentation with $u=\xi(t)$. Conversely, given $\gamma_H=(ue')^y$, surjectivity of $\xi$ on points gives $t$ with $\xi(t)=u$, and $te$ lies in the class image.

**A single class.** Torus reduction on $G$ at the origin $e$, applied with the data $P$, $a$ and `pinned` of the chart, shows that every element $(te)^x$ of the class image satisfies `PreservesPair θ`. For a fixed $\gamma_H$, [uniqueness of the source class](../SimultaneousTransfer/NormClass.md) (`SimultaneousTransfer.normClass`) makes any two matches twisted conjugate; this is where `WeylCompatibility` and characteristic zero are used. Together with stability under twisted conjugation, the class image equals the twisted class of any of its elements.

**Strong regularity.** If some match $q$ satisfies `GeometricallyStrong θ`, then any other match $p$ is a twisted conjugate of $q$, and commutativity of the full stabilizer transports along twisted conjugation by `commutative_conj`. So `StronglyGRegular N γH` is equivalent to `GeometricallyStrong θ p` for each $p$ in the image.

## Rational classes

`stronglyRegular_iff` identifies `StronglyRegular θ p` with `GeometricallyStrong` for $\theta_{\bar F}$ at the scalar extension $p_{\bar F}$. Both sides perform the pair test for $\operatorname{Int}(p)\theta$ after scalar extension and the stabilizer test for $\theta_{\bar F}$ at $p_{\bar F}$; the identity $\operatorname{Int}(p)_{\bar F}=\operatorname{Int}(p_{\bar F})$ is `baseChange_innerIso_hom` from [SubgroupConjugacyDescent](../../GroupScheme/Rational/SubgroupConjugacyDescent.md).

`normFiber N γH` is the set of $p\in G(F)$ with $p_{\bar F}$ in the geometric class image of $(\gamma_H)_{\bar F}$. If $\gamma_H'$ is geometrically conjugate to $\gamma_H$, that is $(\gamma_H)_{\bar F}^y=(\gamma'_H)_{\bar F}$ for some $y\in H(\bar F)$, the two class images coincide by conjugation invariance, hence so do the two fibers. Assume now that $(\gamma_H)_{\bar F}$ is strongly $G$-regular. Either the fiber is empty, or it contains a rational point $p$. In the latter case the geometric class image is the twisted class of $p_{\bar F}$, so the fiber is the set of $q\in G(F)$ with $q_{\bar F}$ twisted conjugate to $p_{\bar F}$, which is `geometricConjugate θ p q`. The strong criterion at $p_{\bar F}$, transferred by `stronglyRegular_iff`, gives `StronglyRegular θ p`.

## Source

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–29, Theorem 3.3.A in the coordinates (3.3.1) and the stable class description after Lemma 3.3.C. The proof above works in the torus coordinates of the chart, as explained in [Norm](Norm.md).
