# Proof of the χ-data comparison

`Langlands.Endoscopy.Cover.chiDataComparison` proves `ChiDataComparisonStatement` of
`Langlands.Endoscopy.Cover.ChiDataComparison`. This compares the twists of the canonical
embedding by χ-data in Kaletha, *On L-embeddings and double covers of tori over local
fields*, §§3.2, 3.4 and 4.1, with the classical χ-data embeddings of Langlands–Shelstad,
*On the definition of transfer factors*, §§2.5–2.6.3. Both directions of
`ChiComparisonLaw` are covered, together with conjugacy for different choices of
representatives and the formulas for a change of χ-data.

The proof applies `chiDataComparisonReduction`, the proof of
`ChiDataComparisonReductionStatement`, to proofs of its seven inputs:

| Input statement | Proof |
| --- | --- |
| `AdmissibleRootsStatement` | `admissibleRoots` (`Cover.AdmissibleSetProof`) |
| `AdmissibleCharacterStatement` | `admissibleCharacter` (`Cover.AdmissibleCharacterProof`) |
| `ChiParameterStatement` | `ChiParameterProof.chiParameter` (`Cover.ChiParameterProof`) |
| `RootChiParameterStatement` | `rootChiParameter` (`Cover.RootChiParameterProof`) |
| `PinnedTitsProductStatement` | `pinnedTitsProduct` (`Cover.PinnedTitsProductProof`) |
| `CanonicalEmbeddingStatement` | `canonicalEmbedding` (`Cover.CanonicalEmbeddingProof`) |
| `GenuineCorrespondenceStatement` | `genuineCorrespondence` (`Cover.GenuineCorrespondenceProof`) |

`ChiDataComparisonReductionProof.md` describes how the clauses of `ChiComparisonLaw`
follow from these inputs. As the reduction requires, the parameter and correspondence
statements enter at the universe instantiations `ChiParameterStatement.{u, u, w}` and
`GenuineCorrespondenceStatement.{u, u, w}`, in which the finite signed index set lies in
the universe of the fields.

## Consequences for classical embeddings

For a pinned realization, an Artin family and a Tits system, the theorem gives a canonical
map $f$ in some base gauge and the law `ChiComparisonLaw` for every canonical map. The
lemmas of `Cover.ChiComparisonWitness` turn the law into statements about the classical
predicate `TransferFactor.IsChiEmbedding` alone, as used for $\Delta_{III_2}$ in
Langlands–Shelstad §3.5. Combined with `chiDataComparison` they need no hypotheses beyond
those of `ChiDataComparisonStatement`.

- `ChiComparisonLaw.classical_eq`: every classical χ-data embedding $c$ has the form
  $c(w)=j(r_p^A(w))\,a(w)\,s(w)$ for some representatives $A$, with $a$ the pinned lift
  of $f$.
- `ChiComparisonLaw.classical_conj`: for fixed χ-data, any two classical embeddings are
  conjugate under $j(\widehat T)$.
- `ChiComparisonLaw.classical_change`: for χ-data $\chi,\chi'$ and $\zeta=\chi'/\chi$,
  the formula $c'(w)=j(z(w))\,c(w)$ with the ordinary cocycle $z$ of $\zeta$ gives a
  classical embedding for $\chi'$ (LS (2.6.3)). Every classical embedding for $\chi'$ is
  conjugate to $c'$, and the genuine characters satisfy
  $\theta_{\chi'}=\theta_\chi\cdot(\delta\circ\pi)$.
