# The first block of a Jacquet module of `Z(Δ)` contains the beginning of `Δ`

Module `Langlands.Covering.KazhdanPatterson.KPSegmentHeadSupport`.

## Mathematical content

Let \(\Delta=[a,b]_\rho\) be a cuspidal segment of length \(k\) and base rank \(r_0\) for the
covers \(G_s\) of \(\mathrm{GL}_s(F)\) in the Kazhdan–Patterson family (`𝒢 s`, the pointwise
product of `K s` with `determinantTwist H c`), and let \(Z=Z(\Delta)_\omega\)
(`IsKPSegmentSocle`: the irreducible socle of the normalized induction of a metaplectic tensor
product of \(\rho\nu_\rho^a,\dots,\rho\nu_\rho^b\) at \(\omega\)). Take a two-block composition
\((b',t')\) of \(\deg\Delta=kr_0\) and an irreducible subquotient \(\sigma\) of the normalized
Jacquet module \(r_{(b',t')}(Z)\) that is a metaplectic tensor product
\((\sigma_1\otimes\sigma_2)_{\omega'}\) of irreducible \(\sigma_1,\sigma_2\). Then the weak class
\([\rho\nu_\rho^a]\) of the first member of \(\Delta\) lies in every weak cuspidal support of
\(\sigma_1\).

As in Kaplan, Lapid and Zou and in module `KPSegment`, \(\nu\) is the absolute value of the
determinant and the segment step is \(\nu_\rho=\nu^{s_\rho}\), where \(s_\rho\) is the
reducibility exponent of \(\rho\) (Proposition 6.10 (2)). So the \(i\)-th member
\(\rho\nu_\rho^{a+i}\) is the twist of \(\rho\) by \(\nu^{s_\rho(a+i)}\); in Lean the first
member is `Δ.val.member 0`.

This is how Kaplan, Lapid and Zou use Proposition 7.2: \(r_{(b',t')}(Z)\) is zero when \(r_0\)
does not divide \(b'\), and is the irreducible
\((Z([a,a+q-1]_\rho)\otimes Z([a+q,b]_\rho))_\omega\) when \(b'=qr_0\). The weak cuspidal
support of \(Z([a,a+q-1]_\rho)\) is \([\rho\nu_\rho^a]+\dots+[\rho\nu_\rho^{a+q-1}]\) (§5.4), and weak
cuspidal supports are invariant under weak equivalence (module `KPWeakSupportTwistInvariance`).

## Declarations

- `not_subsingleton_of_isSubquotient_of_isIrreducible`: a smooth representation with an
  irreducible subquotient is not zero.
- `KPSegmentHeadSupportFor hn hA K H c D ε` (definition): the statement above for the family
  `K, H, c, D, ε`. For every `Δ : KPCuspidalSegment`, `ω`, `Z` with
  `IsKPSegmentSocle … Δ.val ω Z`, every `b t` with `0 < b`, `0 < t`, `b + t = Δ.val.degree`, every
  genuine representation `σ` of the covered Levi of `BlockShape.ofPair b t …`, irreducible `σ₁`
  of the cover of `GL_b` and `σ₂` of the cover of `GL_t`, map of extensions `m` and central
  character `ω'`: if `σ` is a subquotient of `(kpNormalizedJacquet … (BlockShape.ofPair b t …)).obj Z`
  and `IsGenuineMetaplecticTensorProduct … m … (blockPairFamily … σ₁ σ₂) ω' σ`, then
  `kpWeakClassOf … (Δ.val.member 0) _ ∈ S` for every `S` with
  `IsKPWeakCuspidalSupport hn hA K H c D ε σ₁ S`.
- `IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac Δ hZ hS`: every weak cuspidal support of
  `Z(Δ)_ω` is the multiset of the classes of the members `Δ.val.factors l`.
- `IsKPSegmentSocle.member_zero_mem hfac Δ hZ hS`: the class of `Δ.val.member 0` lies in every weak
  cuspidal support of `Z(Δ)_ω`.
- `IsKPSegmentSocle.member_zero_mem_initial hfac Δ hq hZ₁ hS`: the same for
  `Z([a, a + q - 1]_ρ)_{ω₁}`, written with the initial segment `Δ.val.initial q hq`, whose first
  member is that of `Δ`.
- `isGenuineMetaplecticTensorProduct_of_isSubquotient hσ hJ hsub`: if `σ` and `J` are metaplectic
  tensor products along the same block shape and `σ` is a subquotient of `J`, then every
  presentation of `σ` as a metaplectic tensor product is one of `J`.
- `isKPWeaklyEquivalent_fst_of_isSubquotient hfac hb ht h …`: if an irreducible metaplectic tensor
  product `(σ₁ ⊗ σ₂)_{ω'}` along `BlockShape.ofPair b t …` is a subquotient of an irreducible
  metaplectic tensor product `(π₁ ⊗ π₂)_ω` along the same shape, all four factors irreducible,
  then `σ₁` is weakly equivalent to `π₁` (`IsKPWeaklyEquivalent`).
- `IsKPSegmentSocle.mem_isKPWeakCuspidalSupport_of_tensor`: let `0 < q`, let `Z₁` be a
  `Z([a, a + q - 1]_ρ)_{ω₁}`, let `Z₂` be irreducible and let `J` be a metaplectic tensor product
  `(Z₁ ⊗ Z₂)_ω` along `(q · rank, t)`. If an irreducible subquotient `σ` of `J` is a metaplectic
  tensor product `(σ₁ ⊗ σ₂)_{ω'}` of irreducible representations, then the class of `ρν_ρ^a` lies in
  every weak cuspidal support of `σ₁`.
- `forall_pair_cases_of_dvd hN hdvd hnd`: a property `P b t hb ht h` of the two-block
  compositions `(b, t)` of `N = l · r` holds for all of them if it holds for the compositions
  `(q · r, (l - q) · r)` with `0 < q < l` and for those with `¬ r ∣ b`.
- `IsKPSegmentSocle.not_isSubquotient_kpNormalizedJacquet_of_not_dvd Δ hZ hb ht h hdvd hσ hsub`:
  if the base rank of `Δ` does not divide `b`, the normalized Jacquet module of `Z(Δ)_ω` along
  `BlockShape.ofPair b t …` has no irreducible subquotient (the conclusion is `False`).
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_of_dvd hcalc hfac Δ hZ hq hqm hZ₁ hZ₂ …`: the
  statement of `KPSegmentHeadSupportFor` for the composition `(q · rank, (length - q) · rank)`
  with `0 < q < length`, given a `Z₁ = Z([a, a + q - 1]_ρ)_{ω₁}` for `Δ.val.initial q hq` and a
  `Z₂ = Z([a + q, b]_ρ)_{ω₂}` for `Δ.val.terminal q hqm`.
- `KPProductCalculus.kpSegmentHeadSupportFor hcalc hfac hex`: `KPSegmentHeadSupportFor` holds for a
  family with the product calculus (`KPProductCalculus`), factor recovery of metaplectic tensor
  products (`KPTensorFactorsFor`) and, for every cuspidal segment, some `Z(Δ)_ω` (`hex`).
- `kpSegmentHeadSupportFor hζ H hH hn hA c hc ψ hψ D ε`: `KPSegmentHeadSupportFor` holds for the
  Kazhdan–Patterson covers `steinbergKPCocycle … H 0` with parameter `c`, without further
  hypotheses.

## Proofs

- `not_subsingleton_of_isSubquotient_of_isIrreducible`: a subrepresentation of a zero
  representation is zero, and so is its quotient, but an irreducible representation is nonzero.
- `IsKPSegmentSocle.isKPWeakCuspidalSupport_eq`: `Z` embeds in the normalized induction of the
  metaplectic tensor product `τ` of the members of `Δ`. The tensor product `τ` is quasicuspidal
  on the covered Levi (`isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`, from
  `KPCuspidalSegment.factors_quasicuspidal`), and all its blocks have size `rank`, so
  `IsKPWeakCuspidalSupport.eq_of_size_eq` gives the claim.
- `IsKPSegmentSocle.member_zero_mem`: rewrite with the previous lemma and take the index `0`.
- `IsKPSegmentSocle.member_zero_mem_initial`: apply `member_zero_mem` to the cuspidal segment
  `Δ.val.initial q hq`; its first member is definitionally `Δ.val.member 0`.
- `isGenuineMetaplecticTensorProduct_of_isSubquotient`: both `σ` and `J` are irreducible (first
  clause of `IsGenuineMetaplecticTensorProduct`), so `σ ≅ J` by
  `Langlands.CuspidalSupport.NormalHecke.nonempty_iso_of_isSubquotient`; transport with
  `IsGenuineMetaplecticTensorProduct.of_iso`.
- `isKPWeaklyEquivalent_fst_of_isSubquotient`: by the previous lemma `J` is the metaplectic tensor
  products `(σ₁ ⊗ σ₂)_{ω'}` and `(π₁ ⊗ π₂)_ω`. Factor recovery `hfac` at the block `0` gives
  equal weak classes of `σ₁` and `π₁`; unfolding `kpWeakClassOf` (a pair of the rank and a
  quotient class) gives the weak equivalence.
- `IsKPSegmentSocle.mem_isKPWeakCuspidalSupport_of_tensor`: by the previous lemma `σ₁` is weakly
  equivalent to `Z₁`, so every weak cuspidal support of `σ₁` is one of `Z₁`
  (`IsKPWeakCuspidalSupport.of_isKPWeaklyEquivalent`); conclude with `member_zero_mem_initial`.
- `forall_pair_cases_of_dvd`: if `r ∣ b`, write `b = q · r`; then `0 < q` since `0 < b`,
  `q < l` since `0 < t` and `b + t = l · r`, and `t = (l - q) · r`. Substitute and apply `hdvd`.
  Otherwise apply `hnd`.
- `IsKPSegmentSocle.not_isSubquotient_kpNormalizedJacquet_of_not_dvd`: `Z` is a subrepresentation
  of the normalized induction of the metaplectic tensor product `τ` of the members of `Δ`, which
  is quasicuspidal on the covered Levi of `Δ.val.shape`, all of whose blocks have size `rank`.
  `kpNormalizedJacquet_subquotient_subsingleton_of_not_dvd` (module
  `KPSegmentNondivisibleJacquet`) shows that the Jacquet module of `Z` along `(b, t)` is zero,
  since its first block size `b` is not a multiple of `rank`. This contradicts
  `not_subsingleton_of_isSubquotient_of_isIrreducible` for the irreducible subquotient `σ`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_of_dvd`: `KPSegment.split_jacquet_tensor`
  (module `KPSegmentSplitJacquet`, using the product calculus for the comparisons, the skew
  pairing with radical the `n`-th powers and the torus law) shows that the Jacquet module of `Z`
  along `(q · rank, (length - q) · rank)` is a metaplectic tensor product `(Z₁ ⊗ Z₂)_ω`.
  Conclude with `mem_isKPWeakCuspidalSupport_of_tensor`.
- `KPProductCalculus.kpSegmentHeadSupportFor`: apply `forall_pair_cases_of_dvd` with
  `N = deg Δ = length · rank`. For `(q · rank, (length - q) · rank)`, take `Z₁` and `Z₂` from `hex`
  for the cuspidal segments `Δ.val.initial q hq` and `Δ.val.terminal q hqm` and apply
  `mem_isKPWeakCuspidalSupport_of_dvd`. For `¬ rank ∣ b`, the irreducible `σ` contradicts
  `not_isSubquotient_kpNormalizedJacquet_of_not_dvd`.
- `kpSegmentHeadSupportFor`: apply the general theorem with `kpProductCalculus` (from
  `kpProductAssociativity` and `kpOneBlockProduct`), `kpTensorFactorsFor_of_kp`, and the
  representations `Z(Δ)_ω` of `KPCuspidalSegment.exists_socle_head_hilbertFamily` with
  `kpSegmentSocleHead`.

## Source

Kaplan, Lapid, Zou, *Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
doi:10.1090/ert/659: Proposition 7.2 (Jacquet modules of \(Z(\Delta)\)), §5.4 (weak cuspidal
support). The statement serves the Jacquet-module arguments of the proof of Proposition 7.4,
which for unlinked segments follows the proof of Lemma A.7 in Lapid and Mínguez, *On parabolic
induction on inner forms of the general linear group over a non-archimedean local field*,
Selecta Math. 22 (2016), Appendix A.
