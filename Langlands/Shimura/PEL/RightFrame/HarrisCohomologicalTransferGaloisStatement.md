# Cohomological automorphic transfer and the geometric endpoint

These propositions use `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. Write
`n = r + 1`. A datum consists of the totally real field `E`, the CM quadratic extension
`F/E`, the degree-`n` central simple `F`-algebra `A` finite over `ℚ` with a second-kind
involution (`D`), and the Harris signature charts `C`. The charts use the CM section
induced by an embedding `τ₀ : L → ℂ` of the imaginary quadratic subfield `L` of `F`.
The statements on a datum use the standing compactness hypothesis on the adele quotient of `F`.

## Cohomological automorphic occurrence

`ClozelAutomorphicOccurrenceStatement D C` has the hypotheses of
`ClozelSimilitudeTransferStatement D C`. The algebra is a division algebra and either
`n ≥ 3` or `E` has a real place other than the distinguished one. At a finite place `v₀`
split in `F` the algebra is divided above `v₀`, with the unitary group quasi-split
at the other finite places of `E`. The class `c` of `GL_n` over `F` is cuspidal,
of regular highest weight, conjugate self-dual, and supercuspidal at `w` above `v₀`.

The conclusion supplies transfer data consisting of a coefficient number field `K`,
embedding `j : K → ℂ`, finite part `π_f`, algebraic coefficient representation `ρ`
and small level `U`. The predicate `IsClozelSimilitudeTransfer D C c j πf ρ U` includes
the unramified matching for the right-frame Kottwitz polynomial. For the same choice of
transfer data, the two further clauses give a nonzero vector of `π_f` fixed by
`(inverseOpposite U.obj).subgroup` and
`D.IsCohomologicalAutomorphicFinitePart C j πf ρ r`. The latter realizes the tensor of
the complexified finite part with an irreducible archimedean Harish–Chandra module in
automorphic forms. It requires nonzero relative Lie algebra cohomology with coefficients
in `ρ` through `j` in degree `r`.

Clozel realizes the similitude representation in Lemma 5.6 (printed pp. 137–138) and
gives the cohomological nonvanishing in (5.18) (printed p. 139), with the CM coefficient
extension in §5.3 (printed p. 143). Kottwitz's regular highest weight case (printed p. 658)
locates the nonzero cohomology in degree `r`. The published
`ClozelAutomorphicSimilitudeTransferStatement` concludes the three clauses above for
the input from global Jacquet–Langlands transfer and involution stability. The companion
`ClozelMiddleDegreeOccurrenceStatement` expresses occurrence via the Hecke multiplicity
space in the middle degree, related to this automorphic condition by the Matsushima
formula on Kottwitz's printed p. 655. [Automorphic similitude transfer](HarrisClozelAutomorphicTransferStatement.md)
[Transfer and middle-degree occurrence](HarrisClozelSimilitudeTransferStatement.md)

## The Galois representation

`HarrisCohomologicalTransferGaloisStatement D C` assumes division and the same alternative
on the rank or real places. For a transfer output `K, j, π_f, ρ, U` for `c`, it takes the
nonzero level-fixed vector and the degree-`r` cohomological automorphic condition as
premises. For each prime `ℓ` and ring isomorphism `ιℓ : ℂ ≅ ℚ̄_ℓ`, it asserts a
positive integer `a` and a continuous representation `R` of `Gal(F̄/F)` over `PadicAlgCl ℓ`
of dimension `a n` in Clozel's arithmetic normalization. In
`IsClozelAssociatedAt c ιℓ.toRingHom R a`, some spectrum attached to `c` gives, at almost
every finite place `w`, the unramified Euler polynomial
`ιℓ((∏ᵢ (1 − q_w^(r/2) tᵢ X))^a)`, with `q_w` the residue cardinality and `tᵢ`
the eigenvalues of that spectrum at `w`.

Kottwitz's Hecke test on printed p. 655 selects the finite part in level cohomology.
Over `ℚ̄_ℓ` the corresponding part can be isolated by the generalized eigenspace
for eigenvalue `1` of a Hecke operator rescaled to act by `1` on the selected simple
constituent. Theorem 1 and §6 compute Frobenius polynomials with multiplicity, using
purity to distinguish cohomological degrees. Clozel's calculation on printed pp. 141–142,
with the CM changes on pp. 143–144, supplies the further arithmetic twist. The companion
`HarrisMiddleDegreeGaloisStatement` takes the middle-degree cohomological occurrence as
its input. [Middle-degree Galois statement](HarrisMiddleDegreeGaloisStatement.md)
[Arithmetic normalization over the algebraic closure](../../../Galois/HarrisAlgebraicClosureNormalizationStatement.md)

## Every datum and assembly

`ClozelAutomorphicOccurrenceEveryDatumStatement` and
`HarrisCohomologicalTransferGaloisEveryDatumStatement` quantify the respective statements
over data in universe `0`. The Galois representation carriers have universe `uV`.

`HarrisEvenGeometricMultiplicityPurityAssemblyStatement` takes
`HarrisEvenOnePlaceDatumStatement`, followed by the two every-datum statements in that
order. It concludes `HarrisEvenGeometricMultiplicityUniverseZeroStatement.{uV, uW}`.
The endpoint concerns `F = E L` with `[E : ℚ]` even and `n ≥ 2`, for a cuspidal class
of regular highest weight, conjugate self-dual and supercuspidal at a finite place
whose residue characteristic splits in `L`. The one-place input combines Clozel's
prescribed split-place division profile with the Harris signature and CM type. It
supplies the datum for the occurrence statement, whose output supplies the input to
the Galois statement. The endpoint has spectral presentations of local factor universe
`uW`. The published companion
`HarrisEvenGeometricMultiplicityAssemblyStatement` assembles that same endpoint using
the tower representability, middle-degree occurrence, and middle-degree Galois statements.
[Geometric endpoint and assembly](HarrisEvenGeometricMultiplicityAssemblyStatement.md)

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145. Proposition 2.3 and its
  remark, printed pp. 105–106, give the one-place profile. Lemma 5.6 and (5.18),
  pp. 137–139, give the extension to similitudes and cohomological nonvanishing.
  Théorème 5.3 is on p. 132, with the polynomial and twist calculation on pp. 141–142.
  Section 5.3 and Théorème 5.7, pp. 142–144, give the CM case.
  Literature ID `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
  [Article](https://www.numdam.org/item/PMIHES_1991__73__97_0/)
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665. The Matsushima formula and Hecke test
  are on printed p. 655, Theorem 1 and the regular highest weight case on pp. 657–658,
  and the weight separation in §6 on p. 664. Literature ID
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
  [Article](https://link.springer.com/article/10.1007/BF02100620)
- M. Harris, *Supercuspidal representations in the cohomology of Drinfel'd upper half
  spaces; elaboration of Carayol's program*, Invent. Math. 129 (1997), 75–119.
  Section 1, printed pp. 79–80, gives the conjugate places and signature. Section 2,
  pp. 88–89, gives the compositum, CM type, and reflex field used for the datum.
  Literature ID `harris-1997-drinfeld-cohomology`, SHA-256
  `aea284b917442459028b710dbfd9ae537631490504f3bc6d54a1e76ee697e0d9`.
