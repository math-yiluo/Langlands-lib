# Aubert comparison of normalized operators on an induction

`Langlands.Endoscopy.CoTempered.AubertComparisonStatement` states Corollary B.3.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 159–161, on the carrier of an actual induction, in the form used in §6.3 (Lemma 6.3.2 and the comparison on p. 108). The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The file states these results and does not prove them. The conclusions are the comparison forms `OrdinaryProportionality`, `SupportDecomposition` and `ComponentwiseProportionality` of `Langlands.Endoscopy.CoTempered.OppositeEigenvaluesStatement`.

## Which parabolic carries which operator

In §6.3 the operator to be computed is the normalized self-intertwining operator $A=\langle\tilde u,\tilde\pi_M\rangle R_P(w_u,\tilde\pi_M,\psi)$ on the co-tempered induction $V=I_P(\pi_M)$. Corollary B.3.3 is applied with the source's tempered representation equal to $\sigma_M=\widehat{\pi_M}$ on the opposite parabolic $\bar P$: the source's $I_P(\pi)$ is $I_{\bar P}(\sigma_M)$, whose opposite parabolic is $P$, and the source's $I_{\bar P}(\hat\pi)$ is $V$. With $R$ the normalized self-intertwining operator of $I_{\bar P}(\sigma_M)$, Corollary B.3.3 gives $\hat R=c\,A$ with $c\ne0$, so $A=c^{-1}B$ for the transported dual $B$ of $R$. The constants of the conclusions are these inverses.

## The data

`restrictObj Q j ρ hs hq` is the restriction of a representation `ρ` of $G$ along `j : H →* G`, as an object of the full subcategory of smooth representations of $H$ given by `Q`, and `restrictHom` restricts a map of representations of $G$.

`AubertModel ρ A σ R` concerns a representation `ρ` of a group $G$ on $V$ with an operator `A` commuting with it, and a representation `σ` of $G$ (the tempered induction) with an operator `R` commuting with it. It consists of

* a group `H` with a homomorphism `restrict : H →* G`; in the source $H=G$ when $G$ is connected and $H=G^\circ$ when $G=\mathrm O_{2n}(F)$;
* a full subcategory `Q` of smooth representations of `H`, for instance those of finite length, containing the restrictions `M.restricted` of `ρ` and `M.tempered` of `σ`, which are smooth (`smooth`, `mem`, `temperedSmooth`, `temperedMem`);
* an additive, `ℂ`-linear, faithful functor `D` on `Q` representing Aubert duality, and an additive `ℂ`-linear functor `I` from a full subcategory `QL` of smooth representations of a group `L` to `Q`, representing parabolic induction from the Levi subgroup;
* an identification `ι` of `D` applied to the restriction of `σ` with the restriction of `ρ` (Theorem B.2.3(5));
* an invertible linear map `B` of $V$ equal to `dualMap D ι ι` of the restriction of `R`, the transported Aubert dual of `R` (`transports`).

`M.operator` and `M.temperedOperator` are `A` and `R` as endomorphisms of the restrictions.

`AubertPiece D I ι R A` is one summand on which the argument of Corollary B.3.3 runs; its objects and maps lie in `Q` and `QL`. On the tempered side `inXt : Xt ⟶ W` and `inZt : Zt ⟶ W` map into the restricted tempered induction, and `R` restricted to `Xt` is the unnormalized operator `T : Xt ⟶ Yt` followed by the map `E : Yt ⟶ Zt` induced from the extension isomorphism and by `inZt` (`tempered`). On the dual side `inXc` and `inZc` map `Xc` and `Zc` into the restriction of `ρ`; `ιX` and `ιZ` identify them with the images of `Xt` and `Zt` under `D`, compatibly with `ι` (`dualX`, `dualZ`). The target `Zc` is identified with the induction `I τ` by `μ`, the dual of `Yt` with `I τw` by `ιY`, and `A` restricted to `Xc` is the unnormalized operator `U : Xc ⟶ I τw` followed by the map induced from the extension isomorphism `E' : τw ≅ τ`, by `μ⁻¹` and by `inZc` (`coTempered`). The remaining fields are the hypotheses of `NormalizedAubertStatement` in `Langlands.Endoscopy.CoTempered.AubertOperatorStatement`: the dual of `E` is induced from `e` (`dualE`), the deformation of `dualMap D ιX ιY T` and `U`, nonvanishing of `T`, `U` and `E`, and irreducibility and countable dimension of $\tau=\hat\pi$.

`AubertModel.Ordinary` covers cases (1) and (2a) of Proposition B.3.2: one piece whose map `inXc` is surjective. In case (1) $H=G$; in case (2a) $H=G^\circ$, and by Lemma 2.1.3(a) the restriction of the induction to $G^\circ$ is induced from $P^\circ$. Typically `inXt`, `inZt`, `inXc` and `inZc` are identities.

`AubertModel.Componentwise` covers case (2b): $G=\mathrm O_{2n}(F)$ and the induction is $\mathrm{Ind}_{P^\circ}^G(\pi^\circ)$ by Lemma 2.1.3(b). There are two pieces, indexed by `false` for functions supported in $G^\circ$ and `true` for functions supported in $G\setminus G^\circ$, and complementary subspaces `space b` of $V$, the Aubert duals of $I^\pm_{P^\circ}(\pi^\circ)$. An element `swap` of $G$ exchanges them, as right translation by an element outside $G^\circ$ does. Each `space b` lies in the image of its piece (`covers`), and the target of piece `b` lands in `space (perm b)` (`target`). In the source the operator sends $I^\pm_{P^\circ}$ to $I^{\pm\delta}_{P^\circ}$ with $\delta=\det(w)$; `perm` records this.

## The statements

`AubertComparisonStatement`: for every `M : AubertModel ρ A`,

* if `M.Ordinary` holds, then `OrdinaryProportionality A M.B c` for some `c`, that is $c\ne0$ and $A=c\,B$;
* for every `C : M.Componentwise` there are a `SupportDecomposition ρ M.B` with the spaces, element and permutation of `C`, and constants with `ComponentwiseProportionality`, that is $c_b\ne0$ and $Ax=c_b\,Bx$ for $x$ in `space b`. That `B` sends `space b` into `space (perm b)` is part of the conclusion.

`LocalAubertComparisonStatement` is the instance for the actual normalized induction `R.ind p c` of a local packet table, the operator `R.selfMap p z c` of any word `z`, and any tempered representation `σ` of the same group with an operator, with the disjunction used in §6.3: if either case applies, then $A$ satisfies `OrdinaryProportionality` with `M.B` or `ComponentwiseProportionality` for some support decomposition for `M.B`.

## Inputs

Neither proportionality nor any scalar local relation is assumed. The inputs are those of `NormalizedAubertStatement` (Aubert duality as a functor on a full subcategory, the analytic families, generic irreducibility, nonvanishing, the dual of the extension, irreducibility of $\hat\pi$), the identifications of the restricted inductions with their pieces and of the dual of the tempered induction with the co-tempered one, the factorizations of the two normalized operators through the extension maps, and the support model of case (2b) with its transformation laws. Hypothesis B.3.1, the conjugate self-duality of $\tau$ and Lemma 2.1.3 enter only through these inputs.
