# Induction for local packet relations

`Langlands.Endoscopy.Classification.StagedInductionStatement W` is a conditional induction principle. For a group `W` with a topology, assume `StandardDescentStatement (Quadratic W)`. For every `C : Claims W`, the nine implications `C.Steps` should yield `C.Conclusion G` for every index `G`. The [standard degree and parameter definitions](StandardDegree.md) fix the order, parameter classes and two special linear factors. In the application $W=W_F$ for a nonarchimedean local field of characteristic zero.

This is a derived statement about dependencies. The source for the local steps is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §§1.5–1.6 pp. 19–23, §1.10 pp. 29–33, Hypothesis 5.1.1 p. 97, Theorem 5.4.1 pp. 102–103 and Hypothesis 6.1.1 with Remark 6.1.2 pp. 103–104. The scheduling of the comparison and general stages follows the [classification dependency graph](../../../notes/endoscopy/classification-interfaces.md#dependency-graph-from-the-endpoints).

## The local hypotheses

`Claims` supplies predicates. To apply the statement one must give them compatible meanings for the **same** chosen packets and pairings, including packets on smaller groups. `paired` should assert the packet and internal pairing, with occurrences over irreducible classes and no built-in unitarity. `Character` adds ECR1 and ECR2. `Relations` adds the distributional A-LIR, the equality of $f'_G(\psi,s_\psi s_u)$ and $f_G(\psi,u)$ for every relevant $u$. `AllParameters` quantifies `Relations` over every A-parameter of the group.

* `Hypothesis1104 G` asks for `Relations` on all tempered parameters of $G$, and `AllParameters H` for **every** $H$ with $N(H)<N(G)$. There is no family restriction in the second clause. `LeviPackets` extracts just the classical residual factors. The product with the GL packets and comparison with actual Levi parameters must be supplied in an application.
* `Hypothesis511 G` asks for `Character` on tempered parameters through degree $N(G)$, with multiplicity-free packets of tempered representations. Its range includes other groups of the same degree. For arbitrary `Claims` it cannot be read off from `Hypothesis1104 G`. The simultaneous tempered stage supplies it.
* `CoStep` records the isolated implication from `Hypothesis1104 G` to `CoStage G` for each $G$. In Theorem 1.10.5(1) the output is a multiplicity-free co-tempered packet with pairing and both character relations. In (2) `scalarLIR G ψ` stands for the assertion for **all** parabolic presentations of $\psi$ from co-tempered $\psi_M$ whose GL summands are irreducible and conjugate-self-dual. For every Levi packet member, every irreducible summand $\pi$ of its induction and every relevant $u$, the normalized self-intertwiner including the Levi extension factor acts on $\pi$ by $\langle s_u,\pi\rangle_\psi$. This is a named predicate. Its realization must supply these quantifiers and the operators.
* `BridgeInputs` requests the two additional properties in Lemma 1.10.2 for the applicable inductions. Each induction is multiplicity-free, and inequivalent inducing classes give disjoint sets of constituents. Repeated occurrences of one Levi class are allowed. The implication to `CoRelations`, including the distributional conclusion of Corollary 1.10.7 over the full co-tempered range, is a separate hypothesis. Its proof must justify the use of the lemma and the passage to that full range.

## Sufficient steps

At $G$, `Below` means all of `Conclusion` for every strictly smaller index. Each row gives the inductive inputs in full. Any other mathematical prerequisites must be discharged in supplying the corresponding implication.

| Field of `Steps` | Inputs | Output at $G$ |
|---|---|---|
| `restricted` | `Below` | `restrictedComparison` |
| `tempered` | `Below`, `restrictedComparison` | `TemperedStage`, meaning `Relations`, multiplicity freedom and tempered members on tempered parameters |
| `co` | `Hypothesis1104`, `LeviPackets`, `Hypothesis511` | `CoStage` |
| `prepare` | `Hypothesis1104`, `CoStage` | `BridgeInputs` |
| `bridge` | `Hypothesis1104`, `CoStage`, `BridgeInputs` | `CoRelations` |
| `general` | `Below`, `restrictedComparison`, `TemperedStage`, `CoStage`, `CoRelations` | `Relations` on parameters outside both special ranges |
| `late` | `Below`, `AllParameters` | `unitarityInput` |
| `unitarity` | `Below`, `AllParameters`, `unitarityInput` | `UnitaryStage` on every parameter |
| `finalComparison` | `Below`, `restrictedComparison`, `AllParameters`, `UnitaryStage` | `spectral` |

The `co` row is a sufficient induction step with explicit access to the §5 inputs. A Lean example applies `CoStep` to the first input alone. The extra arguments do not enter the definition of the source hypothesis. Following Remark 1.10.6, `unitarityInput` should encode the required later results, such as the applicable Arthur Proposition 7.4.3 or Mok Proposition 8.4.2 cited there. The co-tempered output itself carries no unitarity assertion. `spectral` is a place for a final comparison conclusion. It never enters the restricted step at the same degree.

The rationale is induction by standard degree. At a fixed degree, `Below` is the same for all indices there. First apply `restricted` and `tempered` to each of them. Together with the smaller results this gives both ranges of tempered inputs. Strict descent gives `LeviPackets`. Apply `co`, `prepare` and `bridge`, then combine the tempered and co-tempered results with `general` by cases. This gives `AllParameters` before any of the last three rows. At degree zero `Below` is empty, so the implications must cover the boundary cases too. `Conclusion` retains the comparison, tempered stage, both numbered hypotheses, residual packets, co-tempered stage and relations, all-parameter relations, later input, unitarity and spectral result.

## Specialization

For $G=\mathrm O_4$ split, `Hypothesis1104` and `StandardDescentStatement` give all parameters on the residual $\mathrm O_2$ via `splitFourLevi`. The same hypothesis gives all parameters on $\mathrm{Sp}_2$ since $3<4$, even though this has a different family. $\mathrm{SO}_5$ has degree four, so the example uses `Hypothesis511` to recover its tempered `Character`. For a `PadicField` $F$, Lean checks the application `assemble d R s (splitEven 2)` with `W = localWeilGroup F`, `d` the descent statement, `R` the given claims, `s : R.Steps` and `assemble` the staged statement. Its result is `R.Conclusion (splitEven 2)`.

This module states the assembly without proving it. Instantiating the predicates by actual packet constructions, distributions, operators and comparisons and proving the implications are separate obligations. The conditional principle alone asserts no classification theorem.
