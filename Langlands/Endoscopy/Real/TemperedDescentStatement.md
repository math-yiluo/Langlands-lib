# Descent and uniqueness of real tempered stable forms

`Langlands.Endoscopy.Real.Tempered.TemperedDescentStatement` is a conditional proposition for the tempered part of Arthur Theorem 2.2.1(a), (2.2.2)–(2.2.4), and Mok Theorem 3.2.1(a), (3.2.7)–(3.2.9). A stable form must pull back to the prescribed twisted character for every embedding. For a product it must also give the product of the specified factor forms on pure tests. The module states the general reduction and proves the single-pair calculation `onePair`.

Arthur §6.6 p. 354 reduces a nondiscrete parameter to a discrete parameter of a proper Levi and explicitly includes composite data for part (a). Mok §7.6 p. 212 makes the same reduction, emphasizing independence of the embedding. The local settings there are nonarchimedean (Arthur p. 353 and Mok §7.5 p. 208). AGIKMS E.2–E.3 pp. 197–199 calls for this reduction over the reals, both for a product and for a simple datum. The real induction, constant-term and image inputs below remain hypotheses. The argument concerns stable forms only and uses no packet pairing or local intertwining relation from part (b).

## Normalizations and tests

Use `TemperedLeviStatement` for the two series, parameters, embedding characters and standard decompositions. Here $F=\mathbb R$ and $E=\mathbb R$ or $\mathbb C$ respectively. On $\mathrm{GL}_n(E)$ the twist `Side.θ` is `Langlands.Endoscopy.glTwist`, the pinned inverse transpose with the identity or complex conjugation on entries. `GLData` supplies the ordinary correspondence $\phi\mapsto\pi_\phi$ by irreducible unitary Hilbert representations, a nontrivial continuous unitary additive character $\psi$ of $\mathbb R$, and Haar measures on the full GL groups. The application uses the Artin convention of AGIKMS §1.1 and Appendix F, with the Whittaker-normalized factor $\Delta_A$. Take the standard upper unipotent and the character

$$
 u\longmapsto\psi\left(\operatorname{Tr}_{E/F}\sum_{i=1}^{n-1}u_{i,i+1}\right).
$$

`Extension` requires a bounded complex-linear involution $B$ intertwining $\pi(g)$ with $\pi(\theta g)$, an invariant submodule preserved by $B$, and a nonzero linear functional $\Omega$ there transforming by this character and satisfying $\Omega B=\Omega$. Use the smooth vectors and the continuous Whittaker functional on them in the tempered application. The structure imposes the algebraic equations on that submodule. Identifying the actual smooth model, its topology and the normalized extension is external.

All test objects use `SimultaneousTransfer.Tests`. Write $X$ for the orbital quotient `X.Q` when there is no ambiguity. Pulling a linear form on this quotient back by `classOf` gives its values on test representatives. Use twisted orbital integrals on twisted spaces, ordinary ones on ordinary GL, and stable orbital integrals on the endoscopic side. Use Arthur's outer-invariant spaces where prescribed, in particular for positive even orthogonal degree. Take compatible measures throughout, using the chosen Haar coordinates of the test objects, the measures of `GLData` for the GL traces and compatible quotient and unipotent measures for descent. `GLTests.function` realizes a representative as a function of $g$ (of $g\theta$ in twisted coordinates). `Ordinary` and `Twisted` require `HasTraceOn` and `HasTwistedTraceOn` on the whole group. Thus the specified value on each class is the trace of the corresponding trace-class integral of $f(g)\pi(g)$ or $f(g)\pi(g)B$.

A `Comparison` $A$ for $P$ supplies a stable test space $Y$, a form $S$ there, two factor spaces $Y_a$ with forms $s_a$, and a bilinear pure-test map $p$. It supplies a nonempty family of embeddings $e$, their standard images, twisted spaces $X_e$, characters $N_e$, orbital matching rows and linear transfers $T_e:X_e\to Y$. `Realized` requires the row equations `Matching.IsTransfer` and the twisted trace predicates. For one or zero active slots it also requires the scalar padding identity $S(p(x,y))=s_0(x)s_1(y)$. Use the scalar space and identity functional for each missing slot with scalar multiplication as the pure-test map. This makes the padding identity automatic when the surviving slot uses $S$.

In applying these hypotheses one must identify the actual correspondence, embeddings, tests, Haar coordinates, transfer rows with the prescribed normalization and the individual stable factor forms. Neither the equality of orbital integrals alone nor the abstract types of the supplied maps certify those identifications. The spectral assertion `Pullback` equates the `twisted` and `stable` fields of `Comparison.pair S e`, defined by `LocalFormPair.ofTransfer`. In formulas it is

$$
 N_e=S\circ T_e\quad\text{for every }e.
$$

`Solution` adds `Factors` on a product. The same $S$ is used for all $e$, even if two embeddings give different standard images of $P$.

## The real descent inputs

Fix a `Levi` presentation of the datum $P$ with discrete residual $R$ and GL parameters $\tau_i$. Use primes for the comparison at $R$. A `Step` supplies the following maps for normalized parabolic induction (including the square root of the modulus). In particular the constant term is in the convention that evaluation on a Levi character gives evaluation on its normalized induction.

| Map | Source and target | Meaning |
| --- | --- | --- |
| $C$ | $Y\to Z$ | stable normalized constant term to the Levi |
| $L$ | $Z\to Y'$ | ordinary GL contraction on the stable Levi |
| $D_{ed}$ | $X_e\to W_{ed}$ | twisted normalized constant term for occurrence $d$ |
| $U_{ed}$ | $W_{ed}\to Z$ | transfer for that Levi datum (`Term.T`) |
| $K_{ed}$ | $W_{ed}\to X'_{r(ed)}$ | ordinary GL contraction on the twisted Levi |
| $F_a$ | $Y_a\to Y'_a$ | corresponding descent on one endoscopic factor |

For each $e$ there is a finite nonempty list of relevant occurrences with coefficients $c_{ed}$ (`weight`) and residual embeddings $r(ed)$. Supply the full list with its multiplicities and coefficients. A single occurrence of weight one is a special case. The following are **separate** hypotheses in `Step.Compatible`.

1. `GLInputs` identifies the embedding at $r(ed)$ with the lower embedding in the term’s `Levi.Lift`. In particular the embedding characters agree on surviving slots. `Contraction.OnBlocks` uses ordinary traces $t_i$ for $\tau_i$ on the stable Levi and for $\chi_{e,a(i)}\tau_i$ on the twisted Levi, as specified by `Levi.Lift.outerBlock` and `Levi.Lift.twist`. In each case the supplied multilinear test map $q$ satisfies
   $$
   \operatorname{contract}(q((f_i)_i)y)=\left(\prod_i t_i(f_i)\right)y.
   $$
   On $W_{ed}$ the coordinates have already combined each exchanged GL pair into one ordinary GL test. Constructing this identification and the maps on the entire quotient, including the split torus convention of `TemperedLeviStatement`, is part of the application. The formula on pure tests by itself gives no extension theorem.
2. `ConstantTerms` requires orbital matching for $U_{ed}$ and the equality of maps
   $$ C T_e=\sum_d c_{ed} U_{ed} D_{ed}. $$
3. `GLCompatibility` requires $L U_{ed}=T'_{r(ed)} K_{ed}$ for each occurrence.
4. `StableInduction` requires $S=S' L C$. This specifies the induced stable form before testing any twisted identity.
5. `TwistedInduction` is the Whittaker-normalized character formula for the realized traces
   $$ N_e=\sum_d c_{ed} N'_{r(ed)} K_{ed} D_{ed}. $$
   Both sums use the same indexing and weights. Any comparison of normalizations needed for that coincidence must be supplied.
6. `FactorInduction` for a product requires $LCp(x,y)=p'(F_0x,F_1y)$ and $s_a=s'_a F_a$. In particular a factor with only ordinary GL blocks left can descend to the scalar slot.

## What the proposition reduces

The parameter assertion `TemperedLeviStatement` in the imported module states existence of proper presentations for nondiscrete parameters, existence of lifts and the degree bounds `Levi.Decreases`. With these coordinates the first conjunct of `TemperedDescentStatement` asks for a solution at $P$ from the two realizations, the step hypotheses and a solution at $R$. The intended calculation, with $r=r(ed)$ inside each sum, is

$$
 S T_e=S' L C T_e=\sum_d c_{ed} S' L U_{ed}D_{ed}
 =\sum_d c_{ed} S' T'_r K_{ed}D_{ed}
 =\sum_d c_{ed} N'_r K_{ed}D_{ed}=N_e.
$$

For a product evaluate $S'LC$ on $p(x,y)$ and apply the residual product or padding identity at $(F_0x,F_1y)$. Factor induction gives $s_0(x)s_1(y)$.

The last conjunct concerns a family indexed by $i\in J(P)$ for any family of types $J$ over the data $P$, with fixed GL data. Require realization and `Determines` at each index, `Base` at every discrete index and a compatible presentation to another index for each nondiscrete parameter. The residual is already discrete. At a discrete simple datum `Base` accepts either the pullback directly or `StandardChange`. The latter starts with the identity at a standard embedding $e_0$ (trivial character on every active slot) and maps $b_e:X_e\to X_{e_0}$ with $T_e=T_{e_0}b_e$ and $N_e=N_{e_0}b_e$. These equalities express the required embedding comparison on tests. They are additional inputs. AGIKMS Proposition E.4.1 concerns embeddings agreeing on the dual group in the setting of E.4. It transports an identity and by itself does not assert this specific factorization through quotient maps. The same alternative allows an empty residual. At a discrete product use the specified product form with its pullback for all embeddings, as in the comparison of AGIKMS E.3.

`Conclusion` says that the supplied $S$ solves the problem and any other solution equals it. Two different determining arguments implement the distinction in Arthur Theorem 2.2.1, Remark 1.

* For simple data, require the span of the union of the actual images $T_e(X_e)$ to be $Y$. Equality of pullbacks gives equality there. Surjectivity onto the correct stable quotient for one embedding would suffice.
* For products, require that the pure tests span $Y$. Agreement follows from the product identity with **fixed** individual forms. To use this with forms obtained by smaller simple comparisons, identify the two prescribed forms with those solutions. No surjectivity of a product transfer is required.

These are algebraic span hypotheses. In particular one must justify passage to a suitable algebraic test space, or supply a separate continuity and density argument if only a dense span is known. The family conclusion concerns the supplied system, with realization left as a hypothesis.

## Checked specialization

`onePair` assumes no pair in the first slot, one in the second, GL dimension one and residual degree one. The proof simplifies the two balance equations, obtains $N(P)=3$ and sums over the two slots to check the total balance in `Levi.Decreases`. It verifies strict decrease for the residual, each residual slot and each GL block. At a fixed embedding with a unique occurrence of weight one, it collapses the sums using `Fintype.sum_eq_single`. Associativity of linear composition and `GLCompatibility` give $(LC)T_e=T'_r(K_{ed}D_{ed})$. Rewriting by both induction equations and the smaller pullback gives equality of the exported pair's fields. This is a conditional calculation on the actual maps of `Step`.

## Sources and derivation

The weighted map identities above are a sufficient decomposition of the descent argument. The sources motivate the hypotheses and endpoints. The particular splitting into contractions, test maps, finite sums and algebraic span conditions is derived here.

* Arthur, *The Endoscopic Classification of Representations*, §2.1 pp. 56–57, 61 (compatible families and Corollary 2.1.2), §2.2 pp. 62–66 (normalization, Theorem 2.2.1(a), Remarks 1 and 3), §6.6 pp. 353–355. `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §§3.1–3.2 pp. 41–48 (normalized transfer, descent, image and Theorem 3.2.1(a)), §3.3 pp. 50, 52–53, §§7.5–7.6 pp. 208, 212. `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.1–1.5 pp. 16–19, Appendix E.2–E.4 pp. 197–200, Appendix F p. 212. `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
