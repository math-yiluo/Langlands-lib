# Proof of Hilbert symbol surjectivity at a uniformizer

The theorem `Langlands.KTheory.hilbertNormResidueSurjectivity` has type
exactly `Langlands.KTheory.HilbertNormResidueSurjectivityStatement.{u}`, the
proposition of the module
`Langlands.KTheory.HilbertNormResidueSurjectivityStatement`. Let \(F\) be a
nonarchimedean local field, of either characteristic, let \(n\) be positive
with a primitive \(n\)-th root of unity in \(F\) (the witness `hζ`), and let
\(\pi\in F^\times\) satisfy `normalizedUnitOrder F (.ofMul π) = 1`. Then
every element of `rootsOfUnity n F` equals `hilbertNormResidue hζ a π` for
some \(a\in F^\times\). The proof adds no hypothesis to the statement.

## Proof

Let \(R\) be `radicalField F n π`, the splitting field of \(X^n-\pi\)
inside the algebraic closure of \(F\), and let \(\beta\in R\) be the root
`rootOfSplitsXPowSubC`, so \(\beta^n=\pi\) and \(\beta\neq0\). By
`isAbelianGalois_radicalField`, \(R/F\) is a finite abelian Galois
extension. Let \(\chi:\operatorname{Gal}(R/F)\to\mu_n(F)\) be the Kummer
character `kummerCharacter hζ hβ`, and put
\(d=|\operatorname{Gal}(R/F)|\) (`Nat.card`).

1. *\(\beta^d\) lies in \(F\).* By `algebraMap_kummerCharacter`,
   \(\sigma(\beta)=\chi(\sigma)\beta\) for every \(\sigma\). Since
   \(\sigma^d=1\) by Lagrange's theorem (`pow_card_eq_one'`) and \(\chi\)
   is a homomorphism, \(\chi(\sigma)^d=1\), so
   \(\sigma(\beta^d)=\chi(\sigma)^d\beta^d=\beta^d\). As \(R/F\) is Galois,
   an element fixed by every automorphism lies in the image of \(F\)
   (`IsGalois.mem_range_algebraMap_iff_fixed`): \(\beta^d=x\) with
   \(x\in F\), and \(x\neq0\) because \(\beta\neq0\).

2. *\(n\) divides \(d\).* In \(F^\times\) one has \(x^n=\pi^d\), checked
   after the injective map \(F\to R\) from \(x^n=\beta^{dn}=\pi^d\).
   Applying the additive homomorphism `normalizedUnitOrder F` and the
   order-one hypothesis gives
   \(n\cdot\operatorname{ord}_F(x)=d\cdot\operatorname{ord}_F(\pi)=d\) in
   \(\mathbb Z\), hence \(n\mid d\).

3. *\(\chi\) is bijective.* The group `rootsOfUnity n F` has exactly \(n\)
   elements because \(F\) contains a primitive \(n\)-th root of unity
   (`card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot`). Since \(d>0\) and
   \(n\mid d\), \(n\le d\). The character is injective by
   `kummerCharacter_injective`, as \(R\) is the splitting field of
   \(X^n-\pi\). An injective map from a finite set of size \(d\) into one of
   size \(n\le d\) is bijective (`Function.Injective.bijective_of_nat_card_le`).

4. *Surjectivity of the symbol.* Given \(\xi\in\mu_n(F)\), choose
   \(\sigma\) with \(\chi(\sigma)=\xi\), and by
   `arithmeticFiniteArtin_surjective F R` choose \(a\in F^\times\) with
   `arithmeticFiniteArtin F R a = σ`. The comparison
   `hilbertNormResidue_eq_kummerCharacter`, applied in the finite abelian
   extension \(R\) with the root \(\beta\), gives
   `hilbertNormResidue hζ a π = kummerCharacter hζ hβ (arithmeticFiniteArtin F R a)`,
   which is \(\chi(\sigma)=\xi\).

Step 2 replaces the usual Eisenstein argument, which shows that \(X^n-\pi\)
is irreducible and \(R\) has degree exactly \(n\): only the divisibility
\(n\mid[R:F]\) is needed, and it follows from the normalized order alone.

The Library results used are `radicalField` in
`Langlands.ClassFieldTheory.Local.KummerRadicalFields`; `kummerCharacter`,
`algebraMap_kummerCharacter`, `kummerCharacter_injective` and
`isAbelianGalois_radicalField` in `Langlands.KTheory.KummerCharacter`;
`arithmeticFiniteArtin` and `arithmeticFiniteArtin_surjective` in
`Langlands.ClassFieldTheory.Local.Artin.FiniteArtin`; `normalizedUnitOrder`
in `Langlands.ClassFieldTheory.Local.LocalFieldOrder`; and
`hilbertNormResidue` and `hilbertNormResidue_eq_kummerCharacter` in
`Langlands.KTheory.HilbertNormResidue`. The root `rootOfSplitsXPowSubC`
and the remaining lemmas named above are Mathlib's.

## Sources

C. C. Moore, *Group extensions of p-adic and adelic linear groups*,
Publ. Math. IHÉS 35 (1968), §3, printed p. 170 (the page headed 18; p. 14
of the retained PDF): for a nonarchimedean local field, \(S_0(A)\) is
identified with \(\operatorname{Hom}(E_k,A)\) because the range of the
norm-residue symbol generates the roots of unity \(E_k\). The theorem here
proves the stronger assertion that the values at one fixed uniformizer
already exhaust \(\mu_n(F)\). Source ID `moore-1968-group-extensions`,
SHA-256 `dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.

J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
Studies 72 (1971), §15, Remark 15.10, printed p. 152 (PDF p. 154),
describes the \(n\)-th power norm-residue symbol as the composite of the
local reciprocity isomorphism with the Kummer isomorphism
\(\sigma\mapsto(\beta\mapsto\sigma(\sqrt[n]\beta)/\sqrt[n]\beta)\); this is
the description through which `hilbertNormResidue` is defined, and step 4
uses it. Remark 15.9, printed p. 151 (PDF p. 153), fixes the arithmetic
Frobenius convention. Source ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
