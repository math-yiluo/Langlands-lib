# The adelic transfer factor at fixed embeddings

`Langlands.Endoscopy.TransferFactor.Global.deltaAt` implements the definition
following Lemma 6.3.B of Langlands and Shelstad, *On the definition of transfer
factors*, §6.3, `langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.

Fix rational admissible torus embeddings for the current and reference
strongly $G$-regular endoscopic points. The arguments are their torus images
$\gamma_T,\bar\gamma_T$ and their two dual torus elements $s_T,s_{\bar T}$,
together with $\delta\in G(\mathbb A_F)$ and $\bar\gamma_G\in G(F)$.
Admissibility and regularity are conditions on the choice of these inputs.
`diagonal` uses `Langlands.Global.AdelicGroupPoints.rational`, and
`MeetsRational` tests whether some adelic conjugate belongs to its image.

`dAt` chooses the complex unit specified by `HasDValueAt` when a value exists
and returns zero otherwise. `deltaAt` is the complex number
$$\frac{d(\bar\gamma_T,\operatorname{diagonal}(\bar\gamma_G),s_{\bar T})}
{d(\gamma_T,\delta,s_T)}.$$
Here $d$ uses the arithmetic global Tate–Nakayama pairing. In the absence of
an adelic image, a witness to `HasDValueAt` would supply a conjugator and
contradict that absence. Thus `dAt_of_not_image` gives zero. Division by zero
in Lean is zero, so `deltaAt_of_not_image` gives the LS extension by zero.
Likewise `deltaAt_of_not_reference` gives zero for a reference pair failing
the criterion, in particular if no rational reference pair exists.

`dAt_eq` evaluates the choice when the relation has a unique solution.
`existsUnique_hasDValueAt` uses a unique class $\mu_T$, a fixed restriction
of $s_T$, and `Langlands.Stabilization.Elliptic.GlobalTorusTateNakayamaStatement`
from `Langlands.Stabilization.Elliptic.AdelicTorusDuality`. The normalized
isomorphism evaluates that class at the component of the restriction. Any
other witness uses the same class by uniqueness and the same fixed point by
equality on the full cocharacter lattice, giving the same value. Existence and
uniqueness of the class itself and independence of the auxiliary pair are
separate mathematical assertions.
