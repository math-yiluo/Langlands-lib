# The standard unitary line

`Langlands.Endoscopy.Real.Unitary.Line` computes the parameter and the
Whittaker extension in dimension one. This is a direct specialization of
[UnitaryBaseChange](UnitaryBaseChange.md) to the norm on the unitary torus.
The conventions are those of Mok (1.0.1), (2.1.9) and §3.2 for the
Whittaker normalization (`mok-1206-0882-v5`, pp. 6, 9, 45–49, SHA-256
`48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`),
and Clozel, Ch. 1 §§3–4 (`clozel-1982-changement-base-temperees-reels`,
pp. 50–52, SHA-256 `6d138d17889eb39fd8f5fbdd37f08d6dd58c8cfd36780711a68b37de613810f4`).

In scalar coordinates the dual action inverts (`dual_scalar`) and the
real twist sends $z$ to $\bar z^{-1}$ (`twist_det`). Thus the norm
$z\theta(z)=z/\bar z$ lands in `groupU 1` (`normPoint`). For any
$k\in\mathbb Z$, `norm_formula` gives `chi k` as the pullback of the
$k$th power character. `sectionOf` uses this character on the complex
coordinate and has lift coordinate one. The multiplication check uses
$\chi_k(-1)=1$ and $\chi_k(\bar z)=\chi_k(z)^{-1}$ in the parity cases.
`standard_value` computes the first projection after the standard embedding
on $z$ as the scalar $(z/\bar z)^k$, of angular weight $2k$.

`discrete` verifies continuity and bounds the image by a compact image
of the circle. Scalars are semisimple by subtracting the scalar endomorphism.
Commuting with the lift forces a scalar to equal its inverse, so the
centralizer is contained in the two signs.

`rep` acts on the complex line by the same character via determinant.
`functional` is the identity linear form, equivariant because the upper
unipotent group is trivial. `extension` uses the identity operator and
`chi_twist` for intertwining. `twisting_element` proves that **every**
Whittaker twist for this realization acts by the identity on every vector,
directly by normalization. This computation uses the displayed character
as the complex realization. No local correspondence theorem or character
identity for integrated tests follows here.
