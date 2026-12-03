# Inputs to the irreducibility criterion for genuine principal series

The module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityInputStatements`
states three propositions about the genuine principal series
\(V(\omega')\) of a cover of \(\mathrm{GL}_r(F)\). It does not prove them.
Together they give Kazhdan–Patterson Corollary I.2.8,
`KPPrincipalSeriesIrreducibilityStatement`: the theorem
`kpPrincipalSeriesIrreducibility_of_inputs` in the module
`KPPrincipalSeriesIrreducibilityReduction` derives that statement from them.
The module also proves `inverseHilbertPairing_mul_swap`: if \(H\) is the
Hilbert pairing or its inverse, then
\(H^{-1}(x,y)\,H^{-1}(y,x)=1\). This is the interchange law that
`steinbergKPCocycle_diagonal` needs.

## Setting

The first two propositions use exactly the binders of
`KPPrincipalSeriesIrreducibilityStatement`. Here \(F\) is a nonarchimedean
local field containing a primitive \(n\)-th root of unity, with \(n\ne0\) in
\(F\) and \(r>0\). \(H\) is the Hilbert pairing or its inverse.
\(\sigma\) = `steinbergKPCocycle hc ψ n hn hA H c` is the parameter-\(c\)
cover, and `hσ` gives its normalized diagonal formula. `D` is an open local
splitting, whose topology the cover carries. `ε` is a faithful coefficient
character, and \(\Omega\) is a maximal commutative subgroup of the covered
diagonal torus \(\widetilde T\) = `leviPreimage (BlockShape.singletons r) σ`.
The page of `KPPrincipalSeriesIrreducibilityStatement` explains these
choices. For a continuous character \(\omega'\) of \(\Omega\) that agrees
with `ε` on the coefficients, \(\omega\) is its restriction to the centre
\(Z(\widetilde T)\). \(V(\omega')\) is
`(kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω' hω).obj`: the torus induction
of \(\omega'\) followed by normalized induction along the upper triangular
parabolic. The *root condition* on \(\omega\) is the hypothesis of
Corollary I.2.8. For all \(i<j\), the character
`kpRootPowerCharacter σ H c n hA hσ ω i j`, that is
\(x\mapsto\omega(s(\alpha_{ij}^\vee(x)^n))\), differs from
`kpAbsoluteValueCharacter F` and from its inverse.

The third proposition, like `KPPrincipalSeriesHomStatement`, allows an
arbitrary central cocycle
`σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)` with an open
local splitting `D` and `(n : F) ≠ 0`, and any `r`.

## The propositions

### `KPPrincipalSeriesWeylTranslateStatement`

Let \(\omega_1',\omega_2'\) be continuous characters of the same \(\Omega\)
that agree with `ε` on the coefficients. Write \(\omega_1,\omega_2\) for their
restrictions to \(Z(\widetilde T)\). Assume the root condition on
\(\omega_1\). Let \(g\) lift the permutation matrix of
\(w\in S_r\) (`hg : projection σ g = GeneralLinear.permutation r F w`). If
`kpWeylTwist σ hg ω₁ = ω₂`, that is
\(\omega_2(h)=\omega_1(g^{-1}hg)\), then the smooth representations
\(V(\omega_1')\) and \(V(\omega_2')\) are isomorphic.

*Source.* Kazhdan and Patterson, proof of Corollary I.2.8 (printed p. 71,
PDF p. 38). There they deduce from Theorem I.2.6 that, under the root
condition, the pole-cleared operator
\(\text{“}\prod_{\alpha>0,\,w\alpha<0}L(\omega_\alpha^n)^{-1}I_w\text{”}\)
is an isomorphism \(V(\omega')\to V({}^w\omega')\). Three operators are
involved.

- \(I_w:V(\omega')\to V({}^w\omega')\) is the standard intertwining
  operator of printed p. 62 (PDF p. 29). It is the integral of
  \(f(w^{-1}ng)\) over the unipotent subgroup of the positive roots
  \(\alpha\) with \(w^{-1}\alpha<0\), where that integral converges.
- The pole-cleared operator
  \(\text{“}\prod_{\alpha>0,\,w\alpha<0}L(\omega_\alpha^n)^{-1}I_w\text{”}\)
  is defined for every \(\omega\) on printed p. 66 (PDF p. 33), by
  specialization. Let \(\omega_t\) be the unramified quasicharacters
  \(h\mapsto|h^t|_F\) of p. 62 and \(f_t=\Omega_tf\). When
  \(\omega_t\omega\) is dominant,
  \(\prod_{\alpha>0,\,w\alpha<0}L((\omega_t\omega)_\alpha^n)^{-1}I_wf_t\)
  is a polynomial in the \(X_\alpha(t)^{\pm1}\). Its value at \(t=0\)
  defines the operator. This includes the characters with some
  \(\omega_\alpha^n=1\). There \(L(\omega_\alpha^n)=(1-1)^{-1}\) has a
  pole, and \(I_w\) itself is not defined. Kazhdan and Patterson speak of
  \(I_w\) only when every \(L(\omega_\alpha^n)\) is finite, as
  \(\prod L(\omega_\alpha^n)\) times the pole-cleared operator.
- On printed p. 67 (PDF p. 34) they renormalize:
  \[
  I'_w=\prod_{\alpha>0,\,w\alpha<0}
  \Bigl(|n|_F^{-1/2}\,q^{\frac12 f(\omega_\alpha^n)}\,m^{-1}\,
  L(|\cdot|_F\,\omega_\alpha^n)\,L(\omega_\alpha^n)^{-1}\Bigr)\cdot I_w,
  \]
  with the product of the \(L(\omega_\alpha^n)^{-1}\) and \(I_w\) read as
  the pole-cleared operator, as the definition on p. 66 prescribes. Here
  \(q\) is the residue cardinality, \(f(\chi)\) is the conductor exponent
  of \(\chi\), and \(m\) is the measure of the integers.

Theorem I.2.6 (stated on printed p. 67, PDF p. 34, and proved on
pp. 67–71) is the composition law
\(I'_{w_1w_2}=I'_{w_1}I'_{w_2}\) for the renormalized operators. In it
\(I'_{w_1}\) is taken at the translated character \({}^{w_2}\omega'\).
The law does not hold for the unprimed operators. For a simple reflection
\(s\), the composite \(I_sI_s\), where defined, is a scalar multiple of the
identity, and the scalar in general differs from one. The rank-one
computation on printed p. 70 (PDF p. 37) evaluates this scalar.

The root condition makes the scalar factors relating \(I'_w\) to the
pole-cleared operator finite and nonzero. L-values never vanish. For
\(\alpha>0\) with \(w\alpha<0\), the value
\(L(|\cdot|_F\,\omega_\alpha^n)\) is finite because
\(\omega_\alpha^n\ne|\cdot|_F^{-1}\). For \(I'_{w^{-1}}\) at
\({}^w\omega'\), the relevant characters are the inverses
\((\omega_\alpha^n)^{-1}\) of these, so finiteness there uses
\(\omega_\alpha^n\ne|\cdot|_F\). Applying Theorem I.2.6 to
\(w^{-1}w=1=ww^{-1}\), with \(I'_1\) the identity, shows that the
pole-cleared operator is an isomorphism.

In the source, \({}^w\omega'\) is the conjugate character of the
conjugate subgroup \(w\Omega w^{-1}\). Its restriction to the centre is the twist
\({}^w\omega\) of p. 59, which is `kpWeylTwist`. The proposition replaces
\(V({}^w\omega')\) by \(V(\omega_2')\) for a character \(\omega_2'\) of the
same \(\Omega\) with the same central restriction. That is legitimate: on
p. 58 (PDF p. 25) Kazhdan and Patterson observe that the class of
\(V(\omega')\) depends only on \(\omega\), because the class of the torus
representation induced from \(\omega'\) does (§0.3, Stone–von Neumann).
The root condition for \(\omega_1\) implies it for every Weyl twist,
because twisting permutes the root characters and their inverses.

### `KPPrincipalSeriesEndomorphismStatement`

Assume the root condition on \(\omega\). Then the space of endomorphisms of
\(V(\omega')\) has rank one over \(\mathbb C\):
`Module.rank ℂ (V(ω') ⟶ V(ω')) = 1`.

*Provenance (derived).* If \(\omega\) is regular, this follows from
Kazhdan–Patterson, Proposition I.2.2 (printed pp. 61–62, PDF pp. 28–29): the
intertwiners \(V(\omega_1')\to V(\omega_2')\) form a space of dimension at
most one, equal to one when \(\omega_2\) is a Weyl twist of \(\omega_1\).
The Library proves this as `kpPrincipalSeriesHom`, and \(\omega\) is its own
twist by the trivial Weyl element. The proposition also covers nonregular
\(\omega\), where some root character is identically one. That case does
not follow from Proposition I.2.2, but it does follow from Corollary I.2.8
itself, because an irreducible smooth representation of countable dimension
has only scalar endomorphisms. The irreducibility argument needs it there.
If \(\omega\) is not regular, the Weyl translates \({}^w\omega\) are not
pairwise distinct. Then the containments that the source derives from
Lemma I.2.7 give no contradiction, since both a subrepresentation and the
corresponding quotient may contain each distinct translate. Kaplan, Lapid and
Zou need the analogous irreducibility for the product \(\rho\times\rho\) of
two equal cuspidal representations in the proof of their Proposition 6.10(2).
They deduce it from their Theorem 6.2 on intertwining operators by a standard
result, citing Savin for the covering case, or alternatively by the argument
of Lapid–Mínguez, Lemma A.5.

### `KPPrincipalSeriesQuotientJacquetStatement`

Let \(\omega'\) be a continuous character of \(\Omega\) that agrees with
`ε` on the coefficients. Let \(Y\) be a genuine smooth representation (an
object of `KPGenuineSmoothRep σ D.topology ε`), and let
\(f:V(\omega')\to Y\) be a morphism that is surjective on the underlying
spaces. Suppose the normalized Jacquet module of \(Y\) for the covered
Borel subgroup,
`(kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj Y`, is zero.
Then \(Y\) is zero. Here zero means that the carrier is a subsingleton. So a
nonzero quotient of a genuine principal series has a nonzero Borel Jacquet
module.

*Source.* Kazhdan and Patterson, proof of Corollary I.2.8: from
\(\varphi_0(V(\omega')/W)=0\) they conclude \(V(\omega')/W=0\) "by [3] 2.4".
Here \(\varphi_0\) is the Borel coinvariant functor of Proposition I.2.1
(printed p. 61, PDF p. 28). The normalizing twist does not affect vanishing.
Reference [3] is Bernstein–Zelevinsky, *Induced representations of reductive
p-adic groups I*. The 2.4 cited there defines quasicuspidal representations
(printed p. 446, PDF p. 7): those whose Jacquet modules for all proper
standard Levi subgroups vanish. Its Theorem (a) splits every representation
into a quasicuspidal part and a part without quasicuspidal subquotients. Its
part (d) says that a representation induced from a proper standard Levi
subgroup has no quasicuspidal part (printed p. 447, PDF p. 8). The
vanishing statement itself is the support argument of 2.14(1) (printed
p. 449, PDF p. 10), in the case of induction from the minimal Levi
subgroup. In Bernstein–Zelevinsky's notation it runs as follows.

1. Let \(\pi=i_{G,T}(\rho)\) be induced from a representation \(\rho\) of
   the diagonal torus \(T\), the minimal standard Levi subgroup. Since
   \(T\) has no proper standard Levi subgroup, \(\rho\) is quasicuspidal.
   Let \(Q\ne0\) be a quotient of \(\pi\). Choose a standard Levi subgroup
   \(L\) minimal with \(r_{L,G}(Q)\ne0\). Since \(Q\ne0\), such an \(L\)
   exists, \(G\) itself being a candidate.
2. By transitivity of the Jacquet functors (2.3(c), printed p. 446, PDF
   p. 7) and minimality, \(r_{L,G}(Q)\) is quasicuspidal.
3. By exactness (2.3(a)), \(r_{L,G}(Q)\) is a quotient of
   \(r_{L,G}(\pi)\).
4. Suppose \(L\ne T\). In \(\mathrm{GL}_r\) the only standard Levi subgroup
   associated to \(T\) is \(T\) itself, so \(L\) is not associated to \(T\).
   Lemma 2.12 (printed p. 448, PDF p. 9), a case of the geometric lemma
   (Theorem 5.2), builds \(r_{L,G}(\pi)\) from pieces induced from proper
   standard Levi subgroups of \(L\). By Corollary 2.13(b) (printed p. 449,
   PDF p. 10), which follows from 2.4 Theorem (d), (a), \(r_{L,G}(\pi)\)
   therefore has no nonzero quasicuspidal subquotient. This contradicts
   steps 2 and 3.
5. Hence \(L=T\), that is, the Jacquet module \(r_{T,G}(Q)\) for the Borel
   subgroup is nonzero.

The proposition is the contrapositive for the cover: if the Borel Jacquet
module of a quotient vanishes, the quotient is zero. As in the linear case,
every representation of the covered torus is quasicuspidal. Kaplan and
Szpruch, §3 (printed pp. 4366–4369, PDF pp. 5–8), verify the needed facts
for finite central extensions. On printed p. 4368 (PDF p. 7) they verify
the properties of 2.3 (exactness, adjunction and transitivity) and
Theorem 2.4. On printed p. 4369 (PDF p. 8) they verify the geometric lemma
(Theorem 5.2), Lemma 2.12, Theorems 2.8 and 2.9 and Corollary 2.13. The
cuspidal-support facts for covered standard Levi subgroups that such an
argument uses are stated in the Library as `KPLeviCuspidalTheoryStatement`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
  59 (1984), 35–142,
  [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770): §I.1, p. 58
  (PDF p. 25); §I.1, p. 59 (PDF p. 26); Proposition I.2.1, p. 61 (PDF
  p. 28); Proposition I.2.2, pp. 61–62 (PDF pp. 28–29); the standard
  intertwining operators, p. 62 (PDF p. 29); the pole-cleared operators,
  p. 66 (PDF p. 33); the renormalized operators and Theorem I.2.6, p. 67
  (PDF p. 34), with its proof, pp. 67–71 (PDF pp. 34–38); Lemma I.2.7 and
  Corollary I.2.8, p. 71 (PDF p. 38).
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472: 2.3
  and 2.4, pp. 446–447 (PDF pp. 7–8); 2.12–2.14, pp. 448–449 (PDF
  pp. 9–10).
- E. Kaplan and D. Szpruch, *A note on the representation theory of central
  extensions of reductive p-adic groups*, Comm. Algebra 51 (2023),
  4363–4371: §3, pp. 4366–4369 (PDF pp. 5–8).
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over a
  non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087:
  Theorem 6.2, p. 1072 (PDF p. 32); proof of Proposition 6.10, p. 1081
  (PDF p. 41).
