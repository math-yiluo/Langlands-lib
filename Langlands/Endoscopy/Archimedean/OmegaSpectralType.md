# Spectral type of an omega-representation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.1–2, pp. 424 and 427–428, and IV.3.4, p. 461, associate a spectral type to a representation with a common infinitesimal parameter. `OmegaSpectralTypeStatement` gives this construction for Hilbert $\omega$-representations with explicit cocharacter data.

Let $R$ be of inner type and let $p$ be a point of a topological twisted space. Assume that some positive power of its adjoint action fixes the group center pointwise. The continuous character $\omega$ is trivial on the identity component of the fixed center. The statement first gives a twisted differential $A$ at $p$, the bracket-annihilating differential $\eta$ of $\omega$ on the complexified Lie algebra, and existence and uniqueness of the normalized central shift $\delta$ for $A_{\mathbb C}$ and $\eta$ in the sense of `IsCentralShift`.

Take a finite crystallographic root pairing $P$ over the reals, with the roots of $P$ representing coroots of the group. A regular real linear functional fixes a positive system, and $\theta$ is an automorphism preserving that system. Assume a `SpectralCartan` realization $C$ on a split Cartan $H$ with `C.Full`, so the coroot comparison works in both directions. A Cartan representative $T$ of the center action induced by $A_{\mathbb C}$ must satisfy $T(C(m))=C(\theta m)$ on cocharacters. The statement assumes this realization and compatibility.

Write $\kappa$ for the coordinates of $\delta|_H$. A spectral type $t$ is a $W^\theta$-orbit of fixed forms. `C.HasType κ χ t` asserts that for every such form $y$,
$$
 [y]=t\quad\Longleftrightarrow\quad
 \kappa+y\in C.\mathrm{coords}\big(P_H(\chi)\big),
$$
where $P_H(\chi)$ is the full set of Harish-Chandra parameters of $\chi$. For a nonzero admissible $\omega$-representation of finite length with common infinitesimal character $\chi$ on its ordinary Harish-Chandra composition factors, precisely one such $t$ exists. Conversely any two characters with the same type in these coordinates coincide.

The central shift gives the affine equation and the common character gives the ordinary Weyl orbit equation by `PrimarySpectralCharacterStatement`. The shifted intersection result `TwistedSpectralOrbitStatement` then applies. Fullness allows the Weyl orbit in coordinates to be identified with the image of the actual parameter set. For a proper Levi one first uses its own full pairing to obtain its type. Passing to the larger ambient Weyl orbit is a separate operation.
