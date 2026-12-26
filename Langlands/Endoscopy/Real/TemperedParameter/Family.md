# Bounded L-parameters of the quasi-split real classical groups

`Langlands.Endoscopy.Real.TemperedParameter.Family` fixes the family of quasi-split real classical groups of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (AGIKMS), *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2 (`agikms-2410-13504-v3-pdf`), together with their bounded (tempered) L-parameters and the equivalence relation on parameters used in AGIKMS §1.5, pp. 19–20. The Weil groups are those of §1.1, p. 16.

## The groups

`Classical` has four constructors.

| Constructor | Real group | Complex dual | Standard degree |
|---|---|---|---|
| `sp n` | $Sp_{2n}(\mathbb R)$ | $SO_{2n+1}(\mathbb C)$ | $2n+1$ |
| `oddSO n` | split $SO_{2n+1}$ | $Sp_{2n}(\mathbb C)$ | $2n$ |
| `evenSO n η` for $n>0$ | $SO_{2n}^\eta$: $SO(n,n)$ if `η = false`, $SO(n+1,n-1)$ if `η = true` | $SO_{2n}(\mathbb C)$ | $2n$ |
| `unitary N` | quasi-split $U_N$ for $\mathbb C/\mathbb R$ | $GL_N(\mathbb C)$ | $N$ |

The small ranks include the split torus $SO(1,1)$ and the compact torus $SO(2)$ at `evenSO 1 η`, and $U_1$ at `unitary 1`. The groups `sp 0`, `oddSO 0`, `evenSO 0 η` and `unitary 0` are trivial. Both labels `evenSO 0 false` and `evenSO 0 true` denote the same split trivial group. The sign is ignored there and the discriminant character is trivial, as required by the empty determinant.

For positive rank the symplectic and orthogonal groups are given by the Library's `StandardClassical` data (`Langlands.Endoscopy.Real.StandardClassical`): `sp (m+1)` and `oddSO (m+1)` by `StandardClassical.bc .sp m` and `StandardClassical.bc .oddSO m`, and `evenSO (m+1) η` by `evenStandard m η`. The latter is `StandardClassical.evenSO m d r hr` with discriminant `d = evenSign η` ($1$ if `η = false`, $-1$ if `η = true`) and its square root `r = evenRoot η` ($1$ or $i$); `evenRoot_sq` proves $r^2=d$. In `StandardClassical` the middle plane of the even orthogonal form is $\langle 2,-2d\rangle$, and the Weil group acts on the dual group through the quadratic character of $\mathbb R(\sqrt d)/\mathbb R$ (`realDiscriminant`). `Classical.standard?` returns this datum, and `none` for unitary groups and rank zero.

## Bounded parameters of symplectic and orthogonal groups

`StandardParameter G` is a bounded L-parameter of a standard datum `G`: a homomorphic section `sectionMap : G.Section` of the projection ${}^LG = \widehat G \rtimes W_{\mathbb R} \to W_{\mathbb R}$ whose standard image `StandardClassical.image sectionMap : RealWeil →* ComplexGL G.degree` satisfies

- `admissible`: the Library's archimedean `Parameter.IsL` (semisimplicity and continuity on the Weil group, with its algebraicity clause), and
- `bounded`: `Parameter.BoundedOnWeil`, i.e. the closure of the image is compact.

This is AGIKMS §1.5, p. 20 with trivial last $SL_2(\mathbb C)$ factor, where a tempered L-parameter is an L-homomorphism $W_{\mathbb R}\to {}^LG^\circ$ with bounded image of $W_{\mathbb R}$. Since the standard representation is faithful, both conditions are stated on the standard image. `toGL` packages the standard image as a `Parameter.LRep`, `tempered` records that it is `Parameter.TemperedL`, and `ofDiscrete` sends a `StandardClassical.DiscreteParameter` to the underlying bounded parameter.

### The equivalence

AGIKMS §1.5, p. 20 takes A-parameters of $G^\circ$ up to $\widehat{G^\circ}$-conjugacy. For $G = O_{2n}^\eta$ it takes classes of orthogonal representations of determinant $\eta$. The map from parameters of $SO_{2n}^\eta$ is surjective with fibers of size one or two. Here we implement the resulting equivalence by allowing both components of $O_{2n}(\mathbb C)$ as transporters, as in `Langlands.Endoscopy.Real.orthogonalParity`.

`Equiv φ ψ` holds if there is a sign `a : ℤˣ` with `StandardClassical.Related φ.sectionMap ψ.sectionMap a`, i.e. some dual element `h` with $h\cdot \epsilon^a(\varphi(w)) = \psi(w)\cdot {}^w h$ for every $w$, where $\epsilon^a$ is the action of the component $a$ of $O_{2n}(\mathbb C)$. For even orthogonal groups this is conjugacy by $O_{2n}(\mathbb C)$; `DualConj` is conjugacy by the dual group alone ($a=1$).

- `dualOuter_comm`, `dualOuter_invol` and `weilAction_comm` show that the component action is an involution commuting with the Weil action.
- `related_refl`, `related_symm` and `related_trans` (with sign $b\cdot a$ for the composite) make `Equiv` an equivalence relation, recorded as the instance `StandardParameter.setoid`.
- `equiv_bc_iff`: in types B and C the component acts trivially, so `Equiv` is plain dual conjugacy `DualConj`.
- `image_conj`: equivalent parameters have $GL$-conjugate standard images. In types B and C the conjugating matrix is the standard image of `h`; in the even case it is the matrix of $h\,\epsilon^a$ in the orthogonal basis (`orthogonalGL`), and the identity follows from the commutation of the component elements.

The module does not prove the converse of `image_conj` (that $GL$-conjugate standard images come from $O_{2n}(\mathbb C)$-conjugate parameters).

## Bounded parameters of unitary groups

`UnitaryParameter N` is a section `param : Unitary.USection N` of ${}^LU_N = GL_N(\mathbb C)\rtimes W_{\mathbb R}\to W_{\mathbb R}$ (from `Langlands.Endoscopy.Real.UnitaryBaseChange`) whose $GL_N$-coordinate is continuous (`cont`) and bounded (`bounded`), and whose restriction to $W_{\mathbb C}=\mathbb C^\times$ (`Unitary.restriction`) is semisimple (`semisimple`). `UnitaryParameter.Equiv` is conjugacy by $GL_N(\mathbb C)$ inside ${}^LU_N$; reflexivity, symmetry and transitivity give the instance `UnitaryParameter.setoid`.

## The uniform type

`Classical.Parameter G` uses `StandardParameter` for symplectic and orthogonal groups of positive rank. For `sp 0`, `oddSO 0` and `evenSO 0 η` it encodes the unique section of ${}^LG \to W_{\mathbb R}$ by `PUnit` with the total relation. The branch `unitary N` uses `UnitaryParameter N` and its conjugacy relation even at $N=0$. The section is unique there because $GL_0$ is trivial. The quotient `Classical.ParameterClass G` by `Classical.setoid G` uses full orthogonal conjugacy in the even case.
