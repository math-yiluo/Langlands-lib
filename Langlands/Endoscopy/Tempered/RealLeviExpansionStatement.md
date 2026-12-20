# Real Levi factors of the weak intertwining comparison

`Langlands.Endoscopy.Tempered.WeakGlobalization.RealLeviExpansionStatement` supplies the real test data and two local inputs for `WeakLeviTestsStatement`. It uses the matrix trace in `Simultaneous.Place.block`, so a simultaneous family can take `Q v = family.arch v` with `ψ v` sending each allowed real test to its test in `family.archTest v`.

## Real data for a place

Fix a `Signs.RealPacket` $P$ and use the groups, involution and actual bi-$K$-finite test space of `RealLeviSeparationStatement`. The invariant subspace is the test domain. `RealInduction` supplies the following data.

* `regular` requires the irreducibility, inequivalence, unitarity, admissibility, distribution characters, common test compressions and outer transport specified there. `fibres` records each occurrence $k\in J_m$ over $m\in P.\mathrm{members}$, with ordinary class $i(m,k)$. The inducing member is constant on outer orbits and each member occurs. This encodes the disjoint assignment furnished by the real packet description of induction.
* $U$ is an additive ambient group with a map $\iota$ from the local Levi component group and a chosen origin $x_0$. An outer-invariant family of characters $\chi_i$ of $U$ restricts on the occurrences over $m$ to the sign character of `P.label m`. These are the constituent pairing and its compatibility with the Levi pairing.
* The nonzero $c_m$ (`scalar`) is the residual normalization at the chosen origin. It can include the sign constant on the Levi translates in Arthur's argument. The input requires that it depend only on the inducing member. The other base-point factor $\chi_i(x_0)$ can vary among constituents of that induction.

`RealInduction.traces` builds `Signs.TraceData` with these scalars and the following traces, using the Haar measure of `RealPlace`.

$$
 T_m(t)=\sum_{k\in J_m}\chi_{i(m,k)}(x_0)\operatorname{tr}\pi_{i(m,k)}(t).
$$

## Matching the actual operators

Let $X$ index the components in the comparison and $e:X\hookrightarrow M.S$ be the chosen Levi coordinates. `Localizes` maps local component classes to $U$. The image of the localization at $b$ must be $x_0+\iota(P.\mathrm{restrict}(e(b)))$. The class computed from the chosen normalizer lift uses the commuting diagram in `Simultaneous.Localization`.

For that very lift `Splitting` gives inclusions $I_{mk}$ of the constituent Hilbert spaces in the operator model and left inverses $p_{mk}$ with $\sum_{m,k}I_{mk}p_{mk}=1$. It requires the following identities on every occurrence, writing $i=i(m,k)$ and $x$ for the image of the normalizer class.

$$
 W.\mathrm{action}(\psi(t)) I_{mk} = I_{mk}\pi_i(t),\qquad
 W.R I_{mk} = c_m\chi_i(x) I_{mk}.
$$

The first identifies the integrated actions, including the measure and the realization of the test. The second is the real normalized local relation on constituents with the extended packet factor included in $W.R$. The model supplies finite trace coordinates and their integrals. Each coordinate of $W.R\,W.\mathrm{action}(\psi(t)) I_{mk}$ is assumed continuous on the constituent. No Hilbert topology on the whole algebraic model is required.

## Conclusions and scope

The statement gives nonempty test domains and `LinearIndependent ℂ ((T.tests e).trace v)` at every real place. It gives `T.Expands e` for the archimedean block traces. At each place this says

$$
 \operatorname{tr} Q.\mathrm{block}(b,\psi(t)) =
 \sum_m c_m\,\mathrm{parityCharacter}(P.\mathrm{label}(m)(P.\mathrm{restrict}(e(b))))\,T_m(t).
$$

This is a derived reduction of the real calculation. It takes the packet, the analytic inputs above, the localization and the real operator relation as hypotheses. It neither constructs them from classification nor proves the global identity. The same $\psi$ works for all components at that place. Simultaneous global realization, coverage of the dual and the transfer comparison are separate. There is no condition that $X$ be a full torsor or consist only of elliptic components. For the regular comparison one may use the elliptic fibre. Where the exceptional comparison requires all components, the supplied coordinates and operator identities must cover them all. Restricting the conclusion to an elliptic subfamily would not establish that comparison.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, (6.1.5), §6.4, pp. 332–333, 335–336, especially (6.4.3), (6.4.7–8), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §7.4, Remark 7.4.2, Proposition 7.4.3 and (7.4.17–18), pp. 203–204, 207–208, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
