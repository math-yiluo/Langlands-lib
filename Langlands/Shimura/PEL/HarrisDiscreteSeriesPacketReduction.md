# The Harris discrete-series packet from existence and finiteness

The module `Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction` splits
`Langlands.Shimura.KottwitzReal.HarrisDiscreteSeriesPacketStatement` (module
`Langlands.Shimura.PEL.HarrisKottwitzRealInputs`) into an existence statement
and a finiteness statement, and proves that the two together imply it. It states
the two propositions and does not prove them.

## Setting

Throughout, `D` is central simple unitary data, `C` Harris signature charts, and
`ρ` an algebraic representation on a space `W` over a field `L` embedded in
\(\mathbb C\), with `[FiniteDimensional L W]`. Let \(G\) be the real points of
`D.rationalInvolution` and \(G_1\) = `normOne`, the slice \(|\nu(g)|=1\).
All three propositions below have the hypotheses of the packet statement:
`IsIrreducibleCoefficient D ρ`, a character \(\chi\) of the full real centre by
which the coefficient representation \(\xi\) acts
(`HasCentralCharacter σ (D.coefficientRepresentation ρ) χ`), and a Haar measure
\(\mu\) on \(G_1\). A packet member is a `RealRepresentation D C` with
`IsPacketMember D C ρ μ χ`: essentially discrete series against \(\mu\)
(`RealRepresentation.IsDiscreteSeries`), central character \(\chi^{-1}\), and the
infinitesimal character of the contragredient of \(\xi\)
(`HasDualInfinitesimalCharacter D C ρ`). All representations are taken with
carrier spaces in the same universe `h` as in the packet statement, and the
five universe parameters `u v w a h` are those of that statement.

## The two propositions

- `HarrisDiscreteSeriesExistenceStatement D C ρ`: under these hypotheses there is
  a packet member \(P\).
- `HarrisDiscreteSeriesFinitenessStatement D C ρ`: under these hypotheses there
  are \(m\in\mathbb N\) and representations \(Q_0,\dots,Q_{m-1}\) such that every
  packet member is equivalent (`RealRepresentation.IsEquivalent`) to some
  \(Q_i\). The \(Q_i\) themselves need not be packet members.

`HarrisDiscreteSeriesPacketReductionStatement D C ρ` is the implication
existence \(\to\) finiteness \(\to\) packet statement, and
`harrisDiscreteSeriesPacketReduction` proves it.

## Proof of the reduction

`RealRepresentation.isEquivalent_equivalence` records that `IsEquivalent` is an
equivalence relation on `RealRepresentation.{u,v,w,h} D C`, from
`IsEquivalent.refl`, `IsEquivalent.symm` and `IsEquivalent.trans` of
`Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence`.

The rest is the general lemma `exists_fin_transversal_of_finite_cover`. Let
\(r\) be an equivalence relation on a type \(X\) and \(p\) a predicate on \(X\)
with some \(x_0\) satisfying \(p\), and suppose every \(x\) with \(p(x)\) is related
to one of finitely many elements \(Q_0,\dots,Q_{m-1}\). Then there are \(k>0\) and
\(f_0,\dots,f_{k-1}\), each satisfying \(p\) and pairwise unrelated, such that every
\(x\) with \(p(x)\) is related to some \(f_i\). The proof restricts \(r\) to the
subtype \(\{x\mid p(x)\}\) and passes to the quotient \(S\) by it. Sending a class
to the index \(i\) of a \(Q_i\) related to a chosen representative is injective,
since two classes with the same index have representatives related through
\(Q_i\). Hence \(S\) is finite, and it is nonempty because it contains the class
of \(x_0\). With \(k=|S|\) and an enumeration \(e:S\simeq\{0,\dots,k-1\}\)
(`Finite.equivFin`), \(f_i\) is the chosen representative of \(e^{-1}(i)\).
Related \(f_i,f_j\) lie in the same class, so \(i=j\); and \(x\) with \(p(x)\) is
related to \(f_{e([x])}\), the chosen representative of its own class.

Applied with \(X\) = `RealRepresentation.{u,v,w,h} D C`, \(r\) = `IsEquivalent`
and \(p\) = `IsPacketMember D C ρ μ χ`, the existence statement supplies \(x_0\)
and the finiteness statement the cover, and the conclusion is the packet
statement for the same `χ` and `μ`.

## Origin of the two propositions

The split follows the two halves of Harish-Chandra's classification of the
discrete series, *Discrete series for semisimple Lie groups. II. Explicit
determination of the characters*, Acta Math. 116 (1966), 1–111
(`harish-chandra-1966-discrete-series-ii`), Theorem 16, §41, printed p. 96, with
its proof ending on p. 100. From §39 on (printed p. 90) the connected semisimple
group is assumed acceptable, and from §40 on (same page) it is assumed to satisfy
\(\operatorname{rank} G=\operatorname{rank} K\), so that it has a compact Cartan
subgroup \(B\). The introduction, printed p. 3, identifies the character group of
\(B\) with a lattice \(L\) and lets \(L'\) be the set of \(\lambda\in L\) with
\(\varpi(\lambda)=\prod_{\alpha>0}\langle\lambda,\alpha\rangle\neq0\), the regular
elements of \(L\). For each \(\lambda\in L'\), Theorem 16 gives a unique
discrete-series class \(\omega(\lambda)\) with character
\((-1)^q\varepsilon(\lambda)\Theta_\lambda\); it also says that
\(\lambda\mapsto\omega(\lambda)\) is surjective onto the discrete-series classes,
and that \(\omega(\lambda_1)=\omega(\lambda_2)\) exactly when
\(\lambda_1,\lambda_2\) are conjugate under \(W_G\). The first assertion is the
source of the existence statement. The finiteness statement corresponds to the
count on printed p. 3 and in Theorem 15, printed p. 94: for \(\lambda\in L'\), the
set \(\mathcal E_d(\lambda)\) of discrete-series classes with the infinitesimal
character \(\chi_\lambda\) has \([W(\lambda)]/[W_G]\) elements. Here \(W\) is the
Weyl group of \((\mathfrak g,\mathfrak b)\) and \(W(\lambda)\) is the set of
\(s\in W\) with \(s\lambda\in L\); in particular \(\mathcal E_d(\lambda)\) is
finite. Harish-Chandra states these results for a connected semisimple group. As
the page of `Langlands.Shimura.PEL.HarrisKottwitzRealInputs` explains, passing to
the Harris similitude group \(G\) involves its centre and its component group.

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665
(`kottwitz-1992-lambda-adic-simple-shimura`), printed p. 657 (PDF p. 5), defines
\(\Pi_\infty\) as the set of irreducible admissible representations of
\(G(\mathbb R)\) with the central and infinitesimal characters of the
contragredient of \(\xi\), and states that its discrete-series members form a
single \(L\)-packet \(\Pi^0_\infty\). The packet statement lists
\(\Pi^0_\infty\) without repetition; the existence statement says it is
nonempty, and the finiteness statement says it is finite up to equivalence.
