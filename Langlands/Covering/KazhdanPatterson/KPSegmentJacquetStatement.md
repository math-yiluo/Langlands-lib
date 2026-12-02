# Jacquet modules of the two representations of a segment

`KPSegmentJacquetStatement` states the Jacquet module formulas of
Kaplan, Lapid and Zou, Proposition 7.2, for \(Z(\Delta)_\omega\)
and \(L(\Delta)_\omega\). It uses the two representations as
hypotheses and describes their normalized Jacquet modules for the
uniform block shape and all proper two-block shapes.

## Hypotheses

The quantifiers use one universe. The field \(F\) has instances
`Field`, `ValuativeRel`, `TopologicalSpace` and
`IsNonarchimedeanLocalField`. The positive integer `n` has `[NeZero n]`
and `hζ : (primitiveRoots n F).Nonempty`. The construction takes
`hn : (n : F) ≠ 0` and `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`.
The pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F` equals
`KTheory.hilbertNormResiduePairing hζ` or its inverse, allowing the two
choices of convention from reversing reciprocity or the arguments
of the antisymmetric Hilbert symbol.

For each `s : ℕ`, `hc s` states centrality of the kernel of
`typeASteinbergProjection s F`, and
`ψ s : (typeASteinbergProjection s F).ker →* rootsOfUnity n F`
satisfies `ψ s (typeASteinbergDefect α x y) = H⁻¹ x y` for each
root \(\alpha\) and \(x,y\in F^\times\). For any `c : ℤ`, put
`K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` and
`G s := (K s).pointwiseMul (determinantTwist H c)`. The cocycle
`G s` describes the parameter-\(c\) cover. Each `D s` is
`LocalSplitData (projection (G s))`, supplying an open local
splitting and the topology `(D s).topology`. The common faithful
coefficient character is `ε : FaithfulCoefficientCharacter
(rootsOfUnity n F)`.

The `KPSegment` presentation `Δ` has an irreducible genuine base
`Δ.base` of positive rank \(r_0\) with `IsKPQuasicuspidal`
for `G Δ.rank`, `D Δ.rank`, `hn` and the underlying representation
of `Δ.base`. This is the vanishing of the Jacquet module of \(\rho\)
for every proper standard parabolic, as in §5.4. The real exponent
`Δ.exponent` satisfies `IsKPReducibilityExponent hn hA K H c D ε
Δ.rank_pos Δ.base Δ.exponent`. Thus the step \(s_0\) is positive
and the induced product of \(\rho,\rho\nu^s\), for each supplied
tensor product witness, is reducible exactly at \(s=\pm s_0\).
In the source notation \(\nu_\rho=\nu^{s_0}\).

Write \(\Delta=[a,b]_\rho\), \(k=b-a+1\) for `Δ.length`, and
\(d=kr_0\) for `Δ.degree`. The character
`ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ` and genuine
smooth representations `Z` and `L` of the extension of `G Δ.degree`
are supplied. Their hypotheses are `IsKPSegmentSocle hn hA K H c D ε
Δ ω Z` and `IsKPSegmentHead hn hA K H c D ε Δ ω L`, respectively.
They identify the irreducible socle and irreducible cosocle of
the ascending product for \(\omega\), using tensor product
witnesses as in `KPSegmentRepresentation`.

## Conclusions

In the formulas, \(r_\beta\) is the `kpNormalizedJacquet` functor
for the indicated standard block shape \(\beta\).
An equality to \((\pi_1\otimes\cdots\otimes\pi_j)_\omega\) is
expressed by `IsGenuineMetaplecticTensorProduct` applied to the
Jacquet module itself and the indicated ordered family. This
asserts irreducibility, scalar action by \(\omega\) on the ambient
centre, and a nonzero morphism from the restricted block tensor
to the restriction of the Jacquet module on the determinant-power
subgroup. For every listed shape \(\beta\), the tensor condition
is quantified over all `NormalizedTwoCocycle.MapData` comparisons
from its `blockLeviCocycle` with blocks `K (β.size i)`, pairing
`H` and parameter `c`, to `G Δ.degree` along the block embedding
and the identity on the coefficients.

1. For `Δ.shape = (r₀, …, r₀)` the two normalized Jacquet modules
   are the ascending and descending tensors:
   \[
   \begin{aligned}
   r_{(r_0,\dots,r_0)}(Z)&=(\rho\nu_\rho^a\otimes\cdots\otimes\rho\nu_\rho^b)_\omega,\\
   r_{(r_0,\dots,r_0)}(L)&=(\rho\nu_\rho^b\otimes\cdots\otimes\rho\nu_\rho^a)_\omega .
   \end{aligned}
   \]
   The ordered families are `Δ.factors` and `Δ.factorsDown`.
2. For every \(0<l<d\) with \(r_0\nmid l\), both
   \(r_{(l,d-l)}(Z)\) and \(r_{(l,d-l)}(L)\) vanish. The statement
   uses `BlockShape.ofPair` in this order and `Subsingleton`
   of each underlying smooth representation space to express zero.
3. For each cut \(0<q<k\), let
   \(\Delta_{\mathrm{ini}}=[a,a+q-1]_\rho\) and
   \(\Delta_{\mathrm{ter}}=[a+q,b]_\rho\), given by `Δ.initial`
   and `Δ.terminal`. Then
   \[
     r_{(qr_0,(k-q)r_0)}(Z)
     =(Z(\Delta_{\mathrm{ini}})_{\omega_1}\otimes
       Z(\Delta_{\mathrm{ter}})_{\omega_2})_\omega .
   \]
   Lean uses `Δ.initialSplitShape` and `blockPairFamily`. It
   quantifies over both block characters and both genuine
   representations satisfying the corresponding `IsKPSegmentSocle`
   predicates, with initial segment first.
4. For the same cuts,
   \[
     r_{((k-q)r_0,qr_0)}(L)
     =(L(\Delta_{\mathrm{ter}})_{\omega_1}\otimes
       L(\Delta_{\mathrm{ini}})_{\omega_2})_\omega .
   \]
   Lean uses `Δ.terminalSplitShape` and `blockPairFamily`, and
   quantifies over both block characters and both `IsKPSegmentHead`
   witnesses with terminal segment first. In the source the first
   block has size \(s'r_0\), so the change of index \(s'=k-q\)
   gives the terminal interval \([b-s'+1,b]_\rho\) in that block
   and the initial interval \([a,b-s']_\rho\) in the second.

The two-block conclusions range over positive block sizes. The
contragredient identities and essential square integrability are
other conclusions of Proposition 7.2.

## Comparison with the source

In §4.1, Lemma 4.1(1) and (4.3a) give the rank-one and block
normalization of the cocycle of parameter \(c\). Banks, Levy and
Sepanski, §3, obtain the parameter-zero cocycle from the pullback
along \(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\) and the inverse
of the Steinberg symbol on the determinants. Here the symbol is
\(H^{-1}\). `steinbergKPCocycle_equiv` identifies the extension
of `K s` with that of `kpPullbackCocycle (steinbergPushoutCocycle
(hc s) (ψ s)) H 0`, which has this correction by
`kpPullbackCocycle_apply`. `powerBruhatKPCocycle_apply` gives
`G s` as the cocycle of `steinbergKPCocycle` with the twist by
`c`. Using `G s` in pointwise-product form makes the twisted
block cocycles definitionally the same members of the cover
family. The open local splittings in Kazhdan and Patterson,
Proposition 0.1.2 and p. 43, correspond to the supplied `D s`.

The tensor product dictionary is (4.8), p. 1066, and the product
is normalized induction by §5.2, p. 1069. For irreducible blocks,
the tensor of (4.8) satisfies the witness predicate by Lagrangian
restriction and induction (Proposition 3.10, p. 1051).
The quantification over comparisons is a derived formulation.
Two comparison cochains differ by a character of the block
diagonal group into `rootsOfUnity n F`. It factors through the
block determinants and is trivial where each determinant is an
\(n\)-th power. Thus the restricted tensor used by the witness
predicate is independent of the comparison. The page of
`GenuineMetaplecticTensorProduct` gives the derivation.

The quantification over the inner characters in the two cut
formulas is also derived. The paragraph after Definition 7.3
(p. 1083) gives the independence of the weak equivalence classes
of \(Z(\Delta')_{\omega'}\) and \(L(\Delta')_{\omega'}\) from
\(\omega'\). Weak equivalence is twisting by a character trivial
on \(F^{\times n}\) via the determinant (Definition 4.2 and Remark
4.4, pp. 1063–1064). Changing a supplied block realization
therefore gives an isomorphic restriction to the block
determinant-power subgroup. This is the restriction used in the
nonzero morphism condition of `IsGenuineMetaplecticTensorProduct`,
so the tensor formulas can use any such witnesses for the subsegments.
The outer character \(\omega\) acts on the Jacquet modules through
the ambient centre throughout.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. The relevant
locations are Proposition 3.10, p. 1051 (PDF p. 11), §4.1 and
Definition 4.2, pp. 1061–1063 (PDF pp. 21–23), Remark 4.4,
Remark 4.8 and (4.8), pp. 1064–1066 (PDF pp. 24–26), and
§§5.2 and 5.4, pp. 1069–1070 (PDF pp. 29–30). The exponent
is from Proposition 6.10 and its sequel, pp. 1081–1082
(PDF pp. 41–42). The formulas are in Proposition 7.2, p. 1082
(PDF p. 42), and the weak equivalence observation is on p. 1083
(PDF p. 43). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
