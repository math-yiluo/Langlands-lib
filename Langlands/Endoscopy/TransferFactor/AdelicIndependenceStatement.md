# Independence and rational normalization of the adelic factor

`Langlands.Endoscopy.TransferFactor.Global.AdelicIndependenceStatement` states
the comparison in Langlands and Shelstad, *On the definition of transfer
factors*, §6.3, Lemma 6.3.B and the paragraph after the definition of
$\Delta_{\mathbb A}$, `langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.
It uses the quotient $d(\bar\gamma_H,\bar\gamma_G)/d(\gamma_H,\delta)$.

For a global datum `E` and an inner twist `p`, `IsRealization` specifies the
geometric and dual data of the comparison. These are hypotheses on the
realization of the endoscopic groups, including the following requirements.

* `IsAdelicTwist` and `OrbitGeometry` hold at the indicated strong images,
  with lifting and diagonal specialization as in `OrbitGeometry`.
* For each such embedding the dual embedding of LS §1.3 exists. For any
  choice of it the restriction of $s_T$ to the dual of $T_{sc}$ is globally
  invariant and locally liftable to fixed points of the full dual torus.
  The subgroup testing this is `Stabilization.Elliptic.kottwitzGroup`.
* For stably conjugate $H$-points with strong torus images the images are
  related by an `OrbitTransport` matching the restricted dual points. The
  compatibility `PullsBack` is equality on cocharacters. `Stable` means
  conjugacy over the algebraic closure, as used on this locus.

There are four explicit statement inputs. `AdelicOrbitStatement` supplies
cohomological comparison. `Stabilization.Elliptic.GlobalTorusTateNakayamaStatement`
and `AdelicTorusNaturalityStatement` give duality and functoriality.
`TorusVariationVanishingStatement` is the local-global duality input for
classes in `Stabilization.Elliptic.IsTorusVariation`. For $B=\bar F\otimes_F
\mathbb A_F$ it asserts that a class from the kernel of
$$
 H^1(F,T_{sc}(B))\longrightarrow H^1(F,T(B))
$$
pairs trivially with every locally liftable fixed point after reduction modulo
diagonal points. This is the annihilation direction of the torus calculation
in Kottwitz, *Stable trace formula: elliptic singular terms*, §2, (2.1.1),
Theorem 2.2, Lemma 2.4 and Corollary 2.5, and §6, (6.6.1),
`kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.
Indeed each local class maps to zero in the full torus and its local dual
argument lifts there. The local pairing is therefore trivial by naturality.
The statement uses this consequence of the product of local pairings for
arbitrary maximal tori. It does not use the reverse inclusion of annihilators
or assume ellipticity.

The conclusions are uniqueness and existence of the value on images,
invariance of $d$ and $\Delta_{\mathbb A}$ for stably conjugate $H$-points
that are both images and for adelically conjugate $G$-points, and
$d(\bar\gamma_H,\bar\gamma_G)=1$ for each rational reference. This last
version of Lemma 6.3.B(iii) uses the identity class at rational points.
The factor agrees with `deltaWith` for every reference. Finally, when
$\gamma_H$ is an adelic image and the class of $\delta$ meets $G(F)$, the
factor is one. No rational reference needs to be supplied for that assertion.
