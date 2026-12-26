# Bounded parameters of irreducible tempered representations of the real classical groups

`Langlands.Endoscopy.Real.TemperedParameter.Presentation` defines the relation "`φ` is a bounded Langlands parameter of `π`". Here `π` is a representation of one of the quasi-split real classical groups:

- $Sp_{2n}(\mathbb R)$ and $SO(n+1,n)$, for $n = m+1 \ge 1$, are the real points `SplitBC.points b (m+1) ℝ` with the real reductive structure `ClassicalForm.bcReal b (m+1)`.
- $SO^\eta_{2n}(\mathbb R)$, $n = m+1$, with all its real points, is `ClassicalForm.evenSO m (!η) ℝ` with `ClassicalForm.specialReal m (!η)`. Here $\eta$ = `false` is $SO(n,n)$ and $\eta$ = `true` is $SO(n+1,n-1)$, as in `Classical.evenSO`.
- The quasi-split $U_N$ for $\mathbb C/\mathbb R$ is `QuasiSplitUnitary.groupOf Complex.conjAe N` with `ClassicalForm.unitaryReal N`.

The relation is read off from a Knapp–Zuckerman presentation of `π`. The module then states four properties of the relation and does not prove them: existence, independence of the presentation, tempered induction, and invariance under the outer reflection of $SO_{2n}$. Given the existence statement, it chooses the class of parameters of `π`. The parameters themselves (`BCData.parameter`, `EvenData.parameter`, `UData.parameter`) are constructed and proved bounded in `Langlands.Endoscopy.Real.TemperedParameter.Block`, `…Even` and `…Unitary`.

The statements omit $Sp_0$, $SO_1$ and $SO_0$. Each is trivial, so `Classical.Parameter` encodes its unique section by `PUnit`. The unitary statements include $U_0$, with `UnitaryParameter 0` and the trivial section.

## Presentations

Knapp and Zuckerman, *Classification of irreducible tempered representations of semisimple groups*, Ann. of Math. 116 (1982), Part I, pp. 389–391, outline the classification for connected linear real semisimple groups. Part II, §12 p. 473 discusses nondegeneracy, and §14 Theorem 14.2 p. 483 classifies irreducible tempered characters using nondegenerate basic data with trivial $R$-group. For the full real points of a connected reductive group over $\mathbb R$, see Clozel and Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie réductifs II* (1990), pp. 193–194 and §2.1 p. 198. An irreducible tempered unitary representation has a presentation by normalized induction $\operatorname{Ind}_P(\delta\otimes e^\nu)$ from a cuspidal parabolic $P=MAN$ with discrete or nondegenerate limit data and imaginary $\nu$.

Langlands, *On the classification of irreducible representations of real algebraic groups*, §3 (UBC typeset edition, pp. 28, 39–40, 56–58), describes temperedness by boundedness and constructs packets using discrete data and irreducible constituents of induction. Here the interpretation through explicit weights of a fine basic presentation is a formulation to be established. It combines the induction description with the bounded parameter convention in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.3 pp. 16–18 and §1.5 pp. 19–20.

- `IsPresentation π P δ ν`: the data satisfy `P.IsFineBasicData δ ν` (which contains `P.IsCuspidal`), the real part of `ν` vanishes, and an isometric equivalence intertwines `π` with `P.normalizedInduction δ ν`. This is the conclusion of `Langlands.RealReductive.TemperedEmbeddingStatement`. `IsPresentation.of_equiv` transports a presentation along an isometric equivalence of representations.
- `IsSubrepresentation π ρ`: an isometric linear embedding intertwines `π` with `ρ`.
- `Constituent P δ`: a nonzero closed subspace of `δ` that is invariant under the identity component $M^0$ of `P.zeroLeviSubgroup`. On it, $\delta$ is a limit of discrete series (`IsLimitOfDiscreteSeries`) or a discrete series (`IsDiscreteSeriesOfParameter`) of $M^0$. The constituent records a compact Cartan subalgebra `cartan` $=\mathfrak h$ and the Harish-Chandra parameter `lam` $=\lambda$. The relation asks for just one constituent, even for disconnected $M$.
- `IsWeightBasis std 𝔥 𝔞 v wh wa`: the basis `v` of the standard representation consists of joint eigenvectors of $\mathfrak h$ (weights `wh`) and of the split component $\mathfrak a$ (weights `wa`).
- `IsSignElement std P δ v S c`: some $g\in M$ acts by $-1$ on the basis vectors `v k` with `S k`, by $1$ on the others, and $\delta(g) = c$.

The standard representation is `realStd ι`, the complexification $\mathrm{Mat}_\iota(\mathbb R)\to\mathrm{Mat}_\iota(\mathbb C)$, for the symplectic and orthogonal groups. For $U_N$ it is the identity of $\mathrm{Mat}_N(\mathbb C)$.

## Symplectic and orthogonal groups (`OrthoBlocks`)

The cuspidal Levi subgroups are $GL_1(\mathbb R)^a\times GL_2(\mathbb R)^c\times G_-$, with $G_-$ of the same type as $G$, of rank $r$, and with a compact Cartan subgroup. `OrthoBlocks.Index a c r z` indexes the weights of the standard representation:

| block | indices | split weight (`splitWeight`) | compact weight (`compactWeight`) |
|---|---|---|---|
| $GL_1(\mathbb R)$ block $i$ | `(i, s)` | $\pm x_i$ | $0$ |
| $GL_2(\mathbb R)$ block $j$ | `(j, s, s')` | $\pm\beta_j$ | $\pm i e_j$ |
| residual coordinate $l$ | `(l, s)` | $0$ | $\pm i t_l$ |
| zero weights | `Fin z` | $0$ | $0$ |

There is one zero weight for $SO(n+1,n)$ (`zeroWeights .oddSO = 1`) and none for $Sp_{2n}$ or $SO_{2n}$. `isLine i` marks the two weights of the $GL_1(\mathbb R)$ block $i$.

`OrthoBlocks.Matches std P δ ν line plane weight` says that for some constituent with Cartan $\mathfrak h$ and parameter $\lambda$, some basis has these weights, for linear forms $x_i,\beta_j$ on $\mathfrak a$ and $e_j,t_l$ on $\mathfrak h$, and that:

- $\nu = \sum_i i\nu_i x_i + \sum_j 2i\nu'_j\beta_j$, where `line i = (ε_i, ν_i)` and `plane j = (k_j, ν'_j)`. The $GL_1(\mathbb R)$ block carries $\operatorname{sgn}^{\varepsilon_i}|\cdot|^{i\nu_i}$. The $GL_2(\mathbb R)$ block carries $D_{k_j+1}\otimes|\det|^{i\nu'_j}$. On the scalars $e^{t}I_2$ of $GL_2(\mathbb R)$ the twist is $|\det|^{i\nu'} = e^{2i\nu' t}$, which explains the factor $2$.
- $\lambda = \sum_j k_j\,(i e_j) + \sum_l \tfrac{m_l}{2}\,(i t_l)$ with `weight l = m_l`. The discrete series $D_{k+1}$ of weight $k+1$ (lowest $K$-type $k+1$) has Harish-Chandra parameter $k$ in the coordinate whose standard weights are $\pm i e$. The residual parameter has coordinates $\lambda_l = m_l/2$. The data used by `BCData` and `EvenData` impose the parities: $m_l$ is even for $Sp$ and $SO_{2n}$ and odd for $SO_{2n+1}$. Since $k_j\in\mathbb N$, $e_j$ is oriented so that $\lambda$ is dominant on the $GL_2$ block. The limit $D_1$ has $k_j = 0$.
- $\delta$ is $(-1)^{\varepsilon_i}$ on the element of $M$ that is $-1$ on the $GL_1(\mathbb R)$ block $i$ and $1$ elsewhere.

`BCData.Matches` (with $z$ = `zeroWeights b`) and `EvenData.Matches` (with $z = 0$) specialize this to the block data of `…Block` and `…Even`.

- `IsBCParameter b m π φ`: `π` has a presentation `(P, δ, ν)` and block data `D : BCData b` with `D.rank = m + 1`, `D.Matches P δ ν` and `D.parameter h` equivalent to `φ` (`StandardParameter.Equiv`, conjugacy under the dual group).
- `IsEvenParameter m η π φ` uses the same conditions for $SO^\eta_{2(m+1)}(\mathbb R)$ with `D : EvenData η`. Here `StandardParameter.Equiv` allows conjugacy under $O_{2n}(\mathbb C)$. This implements passage from the connected algebraic group's parameter class to its image for the full orthogonal group in AGIKMS §1.5, p. 20. The map has fibers of size one or two.

## Unitary groups (`UnitaryBlocks`, `UData.Matches`)

The cuspidal Levi subgroups of $U_N$ are $GL_1(\mathbb C)^c\times U_{N-2c}$, with the residual unitary group of equal rank. `UnitaryBlocks.Index c r` has two indices `(j, s)` for each $GL_1(\mathbb C)$ block and one index `l` for each residual coordinate. An element $z = e^{t+i\theta}$ of the $GL_1(\mathbb C)$ block $j$ acts on its two coordinates by $z$ and $\bar z^{-1}$, so their weights are $\pm\beta_j + i e_j$. The residual weights are $i t_l$.

`UData.Matches D P δ ν` asks for a constituent and a basis with these weights, with

- $\nu = \sum_j 2i\nu_j\beta_j$ and $\lambda = \sum_j k_j\,(i e_j) + \sum_l \tfrac{m_l}{2}\,(i t_l)$, where `D.block j = (k_j, ν_j)` is the character $(z/|z|)^{k_j}(z\bar z)^{i\nu_j}$ and `D.weight l = m_l`. The parity $m_l\equiv N-1 \pmod 2$ in `UData` makes $\lambda_l = m_l/2$ lie in $\rho + \mathbb Z$.

No sign condition is needed, because $M$ is connected. Choosing the other coordinate of a block replaces $(k_j,\nu_j)$ by $(k_j,-\nu_j)$, which is the conjugate-dual character; the parameter contains both.

`IsUnitaryParameter N π φ`: `π` has a presentation and some `D : UData N` with `D.Matches P δ ν` and `D.parameter` equivalent to `φ` (`UnitaryParameter.Equiv`, $GL_N(\mathbb C)$-conjugacy).

For each of the three relations, `of_equiv` transports it along isometric equivalences of representations and `of_param` along equivalences of parameters.

## Statements

The module states these and does not prove them.

- `ExistenceStatement`: every irreducible unitary representation `π` that is tempered (`IsTempered R π μ₀` for a Haar measure `μ₀` on `R.zeroGroup`) has a parameter, for each of the three families. The binders follow `Langlands.RealReductive.TemperedEmbeddingStatement`.
- `IndependenceStatement` asserts equivalence of two parameters of the same representation. It quantifies over every `π` satisfying the two relations. `IsPresentation` imposes neither irreducibility of `π` nor a trivial $R$-group. For an irreducible input the uniqueness in the cited classification concerns conjugacy of the inducing data $(M,\delta,\nu)$, leaving the unipotent radical free. Thus even for irreducible inputs one must still compare the block constructions. For symplectic and orthogonal groups this includes residual weight sign changes, with the full orthogonal equivalence available in even dimension. For $U_N$ the relevant changes include permuting residual weights and exchanging the two characters in a complex line block by reversing its split exponent. A residual sign change can alter a unitary parameter. For example, the two weights $2$ and $-2$ give distinct characters of $W_{\mathbb C}$ for $U_1$.
- `InductionStatement`: if `(P, δ, ν)` are basic data (`P.IsBasicData δ ν`, not necessarily fine) with imaginary `ν` and block data `D`, every irreducible subrepresentation of $\operatorname{Ind}_P(\delta\otimes e^\nu)$ has the parameter of `D`. This is the statement that the constituents of such an induced representation lie in one L-packet.
- `ReflectionStatement`: let $g\in O^\eta_{2n}(\mathbb R)$ (`ClassicalForm.evenO m (!η) ℝ`), and let an isometric equivalence $e$ satisfy $e\,\pi(h) = \pi'(g h g^{-1})\,e$. Then `π` and `π'` have the same parameters. This compatibility is motivated by the component action of AGIKMS §1.2 p. 17 and the quotient convention of §1.5 p. 20.

## The chosen class

From `hE : ExistenceStatement`:

- `bcParameterClass hE b m π μ₀ hi hu ht` lies in `Quotient (StandardParameter.setoid (.bc b m))`.
- `evenParameterClass hE m η π μ₀ hi hu ht` lies in `Classical.ParameterClass (.evenSO (m+1) η)`.
- `unitaryParameterClass hE N π μ₀ hi hu ht` lies in `Classical.ParameterClass (.unitary N)`.

Each is the class of a parameter chosen by `Classical.choose`. Given also `IndependenceStatement`, the lemmas `bcParameterClass_spec`, `evenParameterClass_spec` and `unitaryParameterClass_spec` show that the class is that of every parameter of `π`. So the class does not depend on the choice.
