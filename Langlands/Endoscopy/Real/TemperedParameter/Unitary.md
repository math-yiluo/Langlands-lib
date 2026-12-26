# Monomial bounded parameters of unitary groups

`Langlands.Endoscopy.Real.TemperedParameter.Unitary` constructs bounded L-parameters of the real quasi-split unitary group $U_N$ from monomial data. It assembles such data from the blocks of a tempered parameter attached to a cuspidal Levi subgroup $GL_1(\mathbb C)^c\times U_{N-2c}$. The output is `UData.parameter D : UnitaryParameter N` (`UnitaryParameter` is in `Langlands.Endoscopy.Real.TemperedParameter.Family`). The L-group ${}^LU_N = GL_N(\mathbb C)\rtimes W_{\mathbb R}$, its sections `Unitary.USection N` and the restriction `Unitary.restriction` to $W_{\mathbb C} = \mathbb C^\times$ are those of `Langlands.Endoscopy.Real.UnitaryBaseChange`. This is the unitary counterpart of `Langlands.Endoscopy.Real.TemperedParameter.Block` and `Langlands.Endoscopy.Real.TemperedParameter.Even`. It reuses the characters `UnitChar` of the first and two lemmas of the second.

AGIKMS, arXiv:2410.13504v3, §1.1 p. 16 and §1.5 pp. 19–20, uses the real and complex Weil groups and takes bounded L-homomorphisms up to dual conjugacy with trivial final $SL_2$ in the tempered case. The construction below produces a representative. For $N>0$ its restriction to $W_{\mathbb C}$ has conjugate-dual sign $(-1)^{N-1}$ as on p. 20.

## Matrices and sections (`UnitaryMonomial`)

- `mono τ a` is the matrix of $e_k\mapsto a_k e_{\tau k}$, with entries given by `mono_apply`. `mono_mul` composes two such matrices and `mono_one` identifies the identity. For an involution `τ` and units `a`, `monoGL τ hτ a` is the invertible matrix, with inverse `mono τ (k ↦ a_{τ k}⁻¹)`.
- `diagGL` is the homomorphism $c\mapsto\operatorname{diag}(c_k)$ from `Fin N → ℂˣ` to $GL_N(\mathbb C)$. `continuous_diagGL` gives continuity of a family of such matrices, and `isSemisimple_diagGL` semisimplicity, by `EvenMonomial.isSemisimple_diagonal`. By `exists_compact_diagGL`, the diagonal matrices with entries of norm one lie in a compact set, the continuous image of the torus `Fin N → Circle` (`continuous_circleToUnits`).
- `incEquiv` identifies `ComplexWeil` $=\mathbb C^\times$ with the subgroup `Unitary.H` of $W_{\mathbb R}$, the image of `RealWeil.ofComplex` (`incEquiv_apply`). `rho ψ` is the representation $h\mapsto\operatorname{diag}(\psi_k(h))$ of `Unitary.H` defined by characters $\psi_k$ of $\mathbb C^\times$, with `rho_inc` evaluating it on $z\in\mathbb C^\times$.
- `action_ofComplex`: elements of $\mathbb C^\times$ act trivially on $GL_N(\mathbb C)$.
- `section_left`: the $GL_N$-coordinate of a section `s` at $w = zj^\varepsilon$ is $\rho(z)C^\varepsilon$. Here $\rho$ is the restriction of `s` to $\mathbb C^\times$ and $C$ is the $GL_N$-coordinate of $s(j)$.

## Monomial data (`UDatum`)

`UDatum ι ε` gives a diagonal unitary representation of $W_{\mathbb C}$ with a monomial conjugate-dual form of sign $\varepsilon$. The characters `ψ k` of $\mathbb C^\times$ act on lines indexed by `ι`. The form has matrix $A\colon e_k\mapsto a_k e_{\tau k}$. The fields encode the following conditions.

- `invol`: $\tau$ is an involution;
- `dual`: $\psi_{\tau k}(\bar z)\psi_k(z) = 1$, which says ${}^t\psi(\bar z)A\psi(z) = A$ for $\psi = \operatorname{diag}(\psi_k)$;
- `sign`: $a_{\tau k} = \varepsilon\,\psi_k(-1)\,a_k$, which says ${}^tA = \varepsilon A\psi(-1)$;
- `unit`: the characters have norm one.

For $\varepsilon = (-1)^{N-1}$ these are the conditions for $\psi$ to be conjugate-dual of sign $(-1)^{N-1}$ with respect to $A$, the shape of the restriction to $W_{\mathbb C}$ of an L-parameter of $U_N$.

The building blocks are:

- `pair χ χ'` on `Unit ⊕ Unit`: a character $\chi$ and its conjugate dual $\chi'$, with $\chi'(\bar z)\chi(z) = 1$, exchanged by $\tau$. The scalars are $a = (1, \varepsilon\chi(-1))$, and the hypothesis $\varepsilon^2 = 1$ gives `sign` (`star_neg_one`: $\overline{-1} = -1$).
- `single m hm` on `Unit`: the line $(z/|z|)^m$ fixed by $\tau$, with $a = 1$. The condition `sign` becomes $\varepsilon(-1)^m = 1$.
- `append D E`, the direct sum on `ι ⊕ κ`; `family D`, the direct sum of a finite family on `α × β`; `reindex e D`, the transport along a bijection `e : κ ≃ ι` (using `EvenDatum.apply_permCongr`).

## The parameter of a datum

For $N>0$, indexing by `Fin N` and taking $\varepsilon=(-1)^{N-1}$ allows `D : UDatum (Fin N) ((-1) ^ (N - 1))` to define a homomorphism from $W_{\mathbb R}$ into ${}^LU_N$. Its matrix coordinate is a crossed homomorphism for the Weil action.

- `D.form` is the invertible matrix $A$ (`monoGL`), and `D.jImage` is $C = A^{-1}J$, where $J$ is the Library's `signedAntidiagonalUnit N ℂ`. Thus $A = JC^{-1}$.
- `gram_conditions` checks the two identities ${}^t\psi(\bar h)A\psi(h) = A$ for $h\in$ `Unitary.H` and ${}^tA = (-1)^{N-1}A\psi(-1)$. By the Library's `gram` (module `Langlands.Endoscopy.Parameter.UnitaryExtensionGram`, proving `GramStatement`), they are equivalent to `Relations Unitary.jLift (rho D.ψ) D.jImage` (`relations`). These are the relations that a pair (restriction to $\mathbb C^\times$, image of $j$) of a section must satisfy.
- `D.toSection hN` (for `0 < N`) is a section chosen from the existence half of the Library's `reconstruction` (module `Langlands.Endoscopy.Parameter.UnitaryExtensionReconstruction`, proving `ReconstructionStatement`). `toSection_spec` records that its restriction is `rho D.ψ` and that its image of $j$ has coordinate `D.jImage`. The second half of `ReconstructionStatement` expresses every section through these two coordinates.
- `restriction_toSection` shows that the restriction to $\mathbb C^\times$ is $z\mapsto\operatorname{diag}(\psi_k(z))$. `left_toSection` gives the coordinate $\operatorname{diag}(\psi_k(z))\,C^\varepsilon$ at $zj^\varepsilon$.
- From this formula:
  - `continuous_left`: the coordinate is continuous;
  - `bounded_left`: its range lies in $K\cup KC$ for the compact set $K$ of `exists_compact_diagGL`;
  - `semisimple`: the restriction is diagonal.

  `D.toParameter hN` is the resulting `UnitaryParameter N`.

`UnitaryParameter.trivial N` is the section $w\mapsto(1,w)$. For $N = 0$ it is the only section.

## Block data and the parameter

`UData N` describes a tempered parameter of $U_N$ attached to a cuspidal Levi subgroup $GL_1(\mathbb C)^c\times U_{N-2c}$. It collects:

- the number `blocks` $= c$ of `GL_1(ℂ)` blocks and the rank `residualRank` $= r$ of the residual group, with `rank`: $r + 2c = N$;
- for each block a pair `block i` $= (k,\nu)\in\mathbb Z\times\mathbb R$, the character `blockChar (k, ν)` $= (z/|z|)^k(z\bar z)^{i\nu}$ (`UnitChar.angular k * UnitChar.norm ν`);
- the residual weights `weight i` $= m_i\in\mathbb Z$, with `parity`: $m_i\equiv N-1 \pmod 2$.

The constructions are:

- `blockDual (k, ν)` $= (z/|z|)^k(z\bar z)^{-i\nu}$ is the conjugate dual $z\mapsto\chi(\bar z)^{-1}$ of `blockChar (k, ν)`. `blockDual_star` checks the duality, and `blockChar_unit` and `blockDual_unit` check norm one. `sign_sq` is $((-1)^{N-1})^2 = 1$, and `sign_weight` derives $(-1)^{N-1}(-1)^{m_i} = 1$ from `parity`.
- `Coord` is the index set `(Fin r × Unit) ⊕ (Fin c × (Unit ⊕ Unit))`, and `card_coord` shows that it has $N$ elements.
- `UData.datum` is the direct sum of the residual lines `single (weight i)`, then the pairs `pair (blockChar (block i)) (blockDual (block i))`.
- `UData.parameter D` transports `datum` to `Fin N` along a bijection obtained from `Fintype.equivOfCardEq`, and takes `toParameter` of the result when $N > 0$. For $N = 0$ it is `UnitaryParameter.trivial 0`. Its restriction to $W_{\mathbb C}$ is $\bigoplus_{\text{blocks}}(\chi\oplus\chi^{c\vee})\oplus\bigoplus_i(z/|z|)^{m_i}$.

The quasi-split real unitary group $U_{N-2c}$ has a compact Cartan subgroup. Let $\lambda$ be the Harish-Chandra parameter of a discrete series or limit of discrete series of $U_{N-2c}$ in standard coordinates, with entries in $\tfrac{N-1}{2}+\mathbb Z$, and take $m_i = 2\lambda_i$. Then the residual sum is the restriction to $W_{\mathbb C}$ of the parameter that the archimedean local Langlands correspondence attaches to it, $\bigoplus_i(z/\bar z)^{\lambda_i}$. This file does not formalize that correspondence.

The module does not prove that the class of the parameter is independent of the chosen bijection or of the order of the blocks.
