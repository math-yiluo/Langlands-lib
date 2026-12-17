# Opposite eigenvalues on two co-tempered summands

`Langlands.Endoscopy.CoTempered.OppositeEigenvaluesStatement` isolates the operator argument in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 6.3.2 and the reduction following it, printed pp. 107–109. The comparison inputs come from Proposition B.3.2 and Corollary B.3.3, pp. 159–161. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Representations and transport

Consider two complex representations of the same group $G$. In the application, $V=I_P(\pi_M)$ is the co-tempered induction and $W=I_{\bar P}(\sigma_M)$ is the tempered induction from the opposite parabolic, with $\sigma_M=\widehat{\pi_M}$. Write $A$ and $R$ for their respective normalized self-intertwiners, including the factors $\langle\tilde u,\tilde\pi_M\rangle$ and $\langle\tilde u,\tilde\sigma_M\rangle$. Both commute with the full action of $G$.

`TwoSummands` gives complementary nonzero subrepresentations. Denote them by $\pi_i$ in $V$ and $\sigma_i$ in $W$, with `false` for $i=1$ and `true` for $i=2$. `ActsBy` means equality with scalar multiplication on every vector of the specified submodule. `TemperedRelation` gives $R|_{\sigma_i}=r_i\,\mathrm{id}$ and $r_2=-r_1$.

Let $B$ be the transported Aubert dual of $R$, supplied as an invertible linear map of $V$. To express the identification of the dual of $\sigma_i$ with $\pi_i$, `AubertTransport` takes a complex-linear map for each $i$

$$
D_i:\operatorname{Hom}_G(\sigma_i,W)\longrightarrow
\operatorname{Hom}_{\mathbb C}(\pi_i,V).
$$

For the inclusions $j_i:\sigma_i\hookrightarrow W$ and $k_i:\pi_i\hookrightarrow V$ the two required equations are $D_i(j_i)=k_i$ and $D_i(Rj_i)=Bk_i$. These are the functoriality inputs used to carry a scalar action across the identifications. This formulation allows different underlying spaces and requires no full-group equivariance of $B$.

## Two forms of the comparison

In the direction used on p. 108, after transporting the operators and identifying the source supports, the inputs are as follows.

* `OrdinaryProportionality` gives $A=cB$ with $c\ne0$ in the cases of Corollary B.3.3(1).
* In the exceptional case of Corollary B.3.3(2), $G=\mathrm O_{2n}(F)$ and the induction is realized from $P^\circ$. `SupportDecomposition` gives complementary submodules $I^+$ and $I^-$ of $V$, indexed by `false` and `true`. They represent functions supported in $G^\circ$ and $G\setminus G^\circ$, respectively. A group element interchanges the supports, as right translation by an element outside $G^\circ$ does. The operator $B$ takes each subspace into the one indexed by its image under a supplied permutation. This allows either determinant sign in the support calculation on pp. 108 and 160–161. `ComponentwiseProportionality` gives $Ax=c_b Bx$ for $x\in I^b$, with each $c_b\ne0$. The additional hypothesis is $A\pi_i\subseteq\pi_i$ for both $i$.

In the exceptional case the statement concludes $c_+=c_-$ and $A=c_+ B$. In either case `OppositeActions` asserts that $A$ acts by the nonzero scalars $c r_i$, with $c=c_+$ in the exceptional case. Any two scalars describing its actions must satisfy $\varepsilon_2=-\varepsilon_1$. Given proposed character values $\chi_2=-\chi_1$, checking the scalar action $\chi_i$ on either summand suffices to obtain both actions.

This is a conditional linear statement. The reduction to the two summands in the setting of Hypothesis 6.1.1, the normalized operators, the Aubert identifications, the support model and its transformation laws, summand invariance in the exceptional case, the tempered relation and the comparisons of Corollary B.3.3 remain inputs. The linear argument needs neither irreducibility nor unitarity once given these data. Computing the proposed character values, proving their opposition and establishing the desired action on a first summand are outside this statement.
