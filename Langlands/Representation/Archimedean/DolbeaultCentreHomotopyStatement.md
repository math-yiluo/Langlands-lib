# The centre of `U(𝔤)` on the Dolbeault complex

Lean module: `Langlands.Representation.Archimedean.DolbeaultCentreHomotopyStatement`. It states
one proposition, `DolbeaultCentreHomotopyStatement` (a `Prop`-valued definition, namespace
`Langlands.Archimedean`), and proves nothing. The objects are those of the modules
`HermitianGrading` and `DolbeaultComplex`.

## Setting and conventions

`(𝔤, K)` is a `HarishChandraPair` with `𝔤` finite-dimensional (`[FiniteDimensional ℂ L]`) and
`G` a Hermitian grading of it, with eigenspaces `𝔭⁺` and `𝔭⁻` of `ad H₀` (eigenvalues `1`, `−1`).
`K` acts on `U(𝔤)` by `envelopingAd`, and `IsCentreKPart z u` (module `HermitianGrading`) says
that `u ∈ U(𝔨)` is central in `U(𝔨)`, fixed by `K`, and `z − u ∈ U(𝔤) 𝔭⁻`; see
`HermitianCentreDecompositionStatement` for the existence of such `u`.

*The complex* (module `DolbeaultComplex`). `V` is a `𝔤`-module (`π`) with an action `ρ` of `K`;
`E` is a `𝔨`-module (`σ`) with an action `σK` of `K`. The cochains `C^q(V; E)`
(`dolbeaultCochains`) are the alternating maps `c : (𝔭⁻)^q → Hom(E, V)` equivariant for `𝔨` and
`K`; `d̄` is `dolbeaultDifferential`. `u_E` is the image of `u ∈ U(𝔨)` under `U(𝔨) → End(E)`
(`UniversalEnvelopingAlgebra.lift ℂ σ`), and `z_V` that of `z ∈ U(𝔤)` under `U(𝔤) → End(V)`.

*Compatibility.* For `V`: `hcov`, `ρ(k) π(X) v = π(Ad(k) X) ρ(k) v`, the last condition of
`IsGKModule` (module `HarishChandraPair`); nothing else is assumed of `V` (no local finiteness,
no continuity, no relation between the action of `𝔨` and the differential of that of `K`). For
`E`: `σK(k) σ(X) e = σ(Ad(k) X) σK(k) e`, which makes `c ↦ c ∘ u_E` preserve `K`-equivariance
for `u` fixed by `K`. `E` need not be finite-dimensional.

## The statement

`DolbeaultCentreHomotopyStatement`: for `E` as above, `z` central in `U(𝔤)` and fixed by `K`, and
`u` with `IsCentreKPart z u`, there is a family of linear operators
`h_V : (alternating maps of degree q + 1) → (alternating maps of degree q)`, one for each complex
vector space `V` of a fixed universe with an action `ρ` of `K` and a `𝔤`-action `π`, such that

1. for `(𝔤, K)`-maps `φ : V → V'` between modules satisfying `hcov`, `h_{V'}(φ ∘ c) = φ ∘ h_V(c)`
   for `c ∈ C^{q+1}(V; E)`;
2. for `V` satisfying `hcov`, `h_V` maps `C^{q+1}(V; E)` into `C^q(V; E)`,
   `(d̄h + hd̄)c = z_V ∘ c − c ∘ (1 ⊗ u_E)` for `c ∈ C^{q+1}(V; E)`, and `hd̄c = z_V ∘ c − c ∘ u_E`
   for `c ∈ C^0(V; E)`.

The family `h` may depend on `ρ` and `π`; it is defined on all alternating maps, and only its
values on cochains are constrained.

*Why it holds, without complete reducibility.* The classical route represents `V ↦ C^i(V; E)` by
`P_i = U(𝔤) ⊗_{U(𝔨)} (Λ^i 𝔭⁻ ⊗ E)`, which resolves `N(E) = U(𝔤) ⊗_{U(𝔨 ⊕ 𝔭⁻)} E` (the Koszul
resolution of a pair), observes that `z` acts on `N(E)` as `1 ⊗ u_E`, and compares two lifts of
the same map to a projective resolution; the `P_i` are projective when the relevant `K`-modules
are completely reducible. A homotopy can instead be built from an explicit contraction of the
resolution that is equivariant for `𝔨` and `K`: by the Poincaré–Birkhoff–Witt theorem
`P_i ≅ U(𝔭⁺) ⊗ S(𝔭⁻) ⊗ Λ^i 𝔭⁻ ⊗ E` as `(𝔨, K)`-modules, with the Koszul differential on
`S(𝔭⁻) ⊗ Λ^• 𝔭⁻`, whose standard contraction is equivariant under `GL(𝔭⁻)`. This needs no
complete reducibility, and no Hecke algebra of the pair for disconnected `K`, because the
homotopy is `K`-equivariant by construction.

## Changes from the informal formulation

* The informal statement asks for the hypotheses on `K` that the proof needs, such as complete
  reducibility of the locally finite `K`-modules involved, stated explicitly. The equivariant
  contraction described above needs none, so the statement assumes none.
* Hypotheses on `V` and `E` are weaker than "`(𝔤, K)`-module" and "finite-dimensional
  `(𝔨, K)`-module": only the compatibility conditions above are assumed.
* Naturality in `V` is stated for `(𝔤, K)`-maps between modules satisfying `hcov`, within one
  universe; degree `0` is stated separately, as `C^{−1}` is not formed.

## Sources

* A. Knapp and D. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  1995 (file `Knapp-Vogan--Cohomological induction and unitary representations (book)--1995.pdf`,
  SHA256 `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`): Theorem 2.122
  (the Koszul resolution of a pair, printed p. 162); Theorem 4.149 (Casselman–Osborne, printed
  p. 312: `z ∈ Z(𝔤)` acts on `H^*(𝔲, V)` as its `U(𝔩)`-component for the decomposition of
  Lemma 4.123(a), printed p. 301, the projection being introduced on printed p. 302). The
  statement is a cochain-level form of Theorem 4.149 for the parabolic subalgebra `𝔨 ⊕ 𝔭⁻` with
  abelian nilradical, with coefficients twisted by `E`.
