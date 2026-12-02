# Finite kernel for the geometric special identity component of an isogeny factor

The theorem `Langlands.AbelianScheme.strictHenselianIsogenyFactorFiniteKernel` proves
`Langlands.AbelianScheme.StrictHenselianIsogenyFactorFiniteKernelStatement`. Under the
hypotheses on the isogeny factor `A`, unipotent `ℓ`-adic monodromy, and the geometric
semiabelian reduction of `J` over `L'`, it gives a homomorphism `ψ : G ⟶ G'` over the
algebraic closure `k̄` of the residue field of `W`. Here `G` is the supplied geometric
special identity component of the Néron model of `A`, `G'` admits a split semiabelian
presentation, and the scheme-theoretic kernel of `ψ` is finite over `k̄`.

The proof applies `strictHenselianIsogenyFactorFiniteKernel_of_prerequisites` to five
theorems. The reduction chooses a residue embedding `k' → k̄`, where `k'` is the residue
field of `W'`, and transports the semiabelian identity component of the geometric
special fibre of the Néron model `N'` of `J_{L'}` to `G'`. It extends `(f ≫ i)_{L'}` to
`N'` by the Néron mapping property and restricts the induced special endomorphism
to `ε₀ : G' ⟶ G'`.

1. `strictHenselianFiniteSeparableDvrExtension` identifies `W'` with the integral closure
   of `W` in `L'` and deduces strict Henselianity by finite local ascent and algebraicity
   of the residue extension.
2. `unipotentMonodromyDivisibleTorsion` shows that every compatible sequence of
   `ℓ`-power torsion points of `A` over `L'` descends to `L`. Each monodromy element has a
   positive power fixing the corresponding Tate module vector because the geometric
   fibre of `Spec L'` is finite. Unipotence implies that the element itself fixes the
   vector, and finite étale descent gives the rational torsion points.
3. `neronDivisibleTorsionSpecialization` supplies the comparison homomorphism `ψ`.
   It lifts compatible torsion points of `G'` to `N'`, applies `f` on the generic fibre,
   and uses the rationality from step 2. The finite component quotient puts the
   reduction of the descended initial point in `G`. Compatibility of the comparison
   map with reduction then puts `ε₀(x)` in the image of `ψ` on `k̄`-points for every
   `ℓ`-power torsion point `x` of `G'`.
4. `neronIsogenyFactorImageDimension` shows that the image of `ε₀` has topological
   Krull dimension at least `d = dim A`. It uses a chain of generizations of the
   special unit on which `ε₀` agrees with multiplication by `n`, which is locally
   quasi-finite on `G'`.
5. `semiabelianTorsionImageFiniteKernel` uses the density of `ℓ`-power torsion to put
   the image of `ε₀` in the closure of the image of `ψ`. The resulting lower bound
   on dimension gives a closed point of `G` isolated in its fibre, since `G` is
   smooth of relative dimension `d` and quasi-compact. Translation and finite type
   then give finiteness of the kernel.

The proof applies the torsion specialization and density methods of Bosch, Lütkebohmert
and Raynaud, *Néron Models* (1990), §7.3, Proposition 3 (printed p. 179), and §7.4,
Proposition 3 and its proof (printed pp. 182–183). The source is registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
