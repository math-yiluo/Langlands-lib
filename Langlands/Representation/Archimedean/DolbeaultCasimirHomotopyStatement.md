# The Casimir homotopy on the Dolbeault complex

Lean module: `Langlands.Representation.Archimedean.DolbeaultCasimirHomotopyStatement`. It states
one proposition, `DolbeaultCasimirHomotopyStatement` (a `Prop`-valued definition, namespace
`Langlands.Archimedean`), and proves nothing. The objects are those of the modules
`HermitianGrading`, `DolbeaultComplex` and `WignerLemma`.

## Setting and conventions

`(𝔤, K)` is a `HarishChandraPair` and `G` a Hermitian grading of it, with grading element `H₀`,
eigenspaces `𝔭⁺` (eigenvalue `1`) and `𝔭⁻` (eigenvalue `−1`) of `ad H₀`, and projections
`pr₊`, `pr₀`, `pr₋` onto `𝔭⁺`, `𝔨`, `𝔭⁻`.

*Casimir data.* A finite family of pairs `(aᵢ, bᵢ)` of elements of `𝔤`, as in `WignerLemma`,
with the hypotheses written in the statement as

* `hsym`: `Σᵢ aᵢ ⊗ bᵢ = Σᵢ bᵢ ⊗ aᵢ`;
* `hinv`: `Σᵢ ([x, aᵢ] ⊗ bᵢ + aᵢ ⊗ [x, bᵢ]) = 0` for every `x ∈ 𝔤` (the hypothesis of
  `wignerHomotopy_identity`);
* `hK`: `Σᵢ Ad(k) aᵢ ⊗ Ad(k) bᵢ = Σᵢ aᵢ ⊗ bᵢ` for every `k ∈ K`.

For a nondegenerate invariant symmetric form `B` and dual bases `e_c`, `e^c` of `𝔤`, the family
`aᵢ = e_c`, `bᵢ = e^c` satisfies all three when `B` is `Ad(K)`-invariant.

*Normalizations.* The Casimir element `Ω = Σᵢ aᵢ bᵢ` acts on a `𝔤`-module `V` by
`Ω_V = Σᵢ π(aᵢ) π(bᵢ)` (`casimirOperator`), with no factor. With dual bases `X_a` of `𝔭⁺` and
`Y^a` of `𝔭⁻` for `B`, and `k_m`, `k^m` of `𝔨`:

* `Ω_𝔨 = Σᵢ pr₀(aᵢ) pr₀(bᵢ) ∈ U(𝔨)` (`kCasimir`), which is `Σ_m k_m k^m`;
* `Z = Σᵢ [pr₊(aᵢ), pr₋(bᵢ)] ∈ 𝔨` (`casimirBracket`), which is `Σ_a [X_a, Y^a]`, the element of
  `𝔭⁺` first;
* `Ω_𝔨 − Z ∈ U(𝔨)` (`casimirKPart`).

Then `Ω = Ω_𝔨 + Σ_a (X_a Y^a + Y^a X_a) = Ω_𝔨 + 2 Σ_a X_a Y^a − Z`.

*The complex* (module `DolbeaultComplex`). `V` is a `𝔤`-module (`π`) with an action `ρ` of `K`;
`E` is a `𝔨`-module (`σ`) with an action `σK` of `K`. The cochains `C^q(V; E)`
(`dolbeaultCochains`) are the alternating maps `c : (𝔭⁻)^q → Hom(E, V)` equivariant for `𝔨` and
`K`. The differential (`dolbeaultDifferential`) is
`(d̄c)(Y₀, …, Y_q)(e) = Σ_j (−1)^j Y_j · c(Y₀, …, Ŷ_j, …, Y_q)(e)`,
and the homotopy (`dolbeaultHomotopy`) inserts in the first slot:
`(hc)(Y₁, …, Y_q)(e) = Σᵢ pr₊(aᵢ) · c(pr₋(bᵢ), Y₁, …, Y_q)(e) = Σ_a X_a · c(Y^a, Y₁, …, Y_q)(e)`.
`u_E` is the image of `u ∈ U(𝔨)` under `U(𝔨) → End(E)` (`UniversalEnvelopingAlgebra.lift ℂ σ`).

*Compatibility.* The statement assumes, for `V`, `hcov`: `ρ(k) π(X) v = π(Ad(k) X) ρ(k) v`, the
last condition of `IsGKModule` (module `HarishChandraPair`); every `(𝔤, K)`-module in the
Library's sense satisfies it, and nothing else is assumed of `V`: no local finiteness, no
continuity, no relation between the action of `𝔨` and the differential of that of `K`. No
compatibility between `σK` and `σ` is assumed, and `E` need not be finite-dimensional, nor `𝔤`.

## The statement

`DolbeaultCasimirHomotopyStatement` (`hsym`, `hinv`, `hK`, `hcov`) has seven conjuncts:

1. `d̄` maps `C^q(V; E)` into `C^{q+1}(V; E)`;
2. `d̄ ∘ d̄ = 0` on all alternating maps (`𝔭⁻` is abelian);
3. `h` maps `C^{q+1}(V; E)` into `C^q(V; E)`;
4. naturality: for a `𝔤`-map `φ : V → V'` (any `V'`), `h(φ ∘ c) = φ ∘ h(c)` for all alternating
   `c`;
5. for `c ∈ C^{q+1}(V; E)`: `(d̄h + hd̄)c = ½ (Ω_V ∘ c − c ∘ (1 ⊗ (Ω_𝔨 − Z)_E))`;
6. for `c ∈ C^0(V; E)`: `hd̄c = ½ (Ω_V ∘ c − c ∘ (Ω_𝔨 − Z)_E)`;
7. if `(Ω_𝔨 − Z)_E = c_E · 1`, then `d̄h + hd̄ = ½ (Ω_V − c_E)` on `C^{q+1}` and
   `hd̄ = ½ (Ω_V − c_E)` on `C^0`.

*Why it holds.* The identity behind 5 is
`(d̄h + hd̄)c(ω ⊗ e) = ½ Ω_V c(ω ⊗ e) + ½ c((Ω_𝔨 + Z) ω ⊗ e) − ½ c(ω ⊗ (Ω_𝔨 − Z) e)`, and
`MinusWedgeCasimirAnnihilationStatement` removes the middle term. It uses
`Ω = Ω_𝔨 + 2 Σ_a X_a Y^a − Z` and `Σ_a [Y, X_a] ⊗ Y^a = Σ_m k_m ⊗ [k^m, Y]` for `Y ∈ 𝔭⁻`. In
degree `0`: `Σ_a X_a Y^a c(e) = ½ (Ω c(e) − c((Ω_𝔨 − Z) e))`.

## Changes from the informal formulation

* Hypotheses on `V` and `E` are weaker than "`(𝔤, K)`-module" and "finite-dimensional
  `(𝔨, K)`-module": only `hcov` is assumed.
* Degree `0` is stated separately (6), because the cochains of degree `−1` are not formed; the
  identity there is the one of 5 with the term `d̄h` absent.
* "`h` is well defined" is conjunct 3 (cochains go to cochains); naturality (4) is stated for all
  alternating maps and all `𝔤`-maps.

## Sources

* A. Knapp and D. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  1995 (file `Knapp-Vogan--Cohomological induction and unitary representations (book)--1995.pdf`,
  SHA256 `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`), Theorem 2.122,
  printed p. 162: the Koszul resolution of the trivial module of a pair. This comparison
  applies only to genuine pair modules, that is, a `(𝔤, K)`-module `V` and a `(𝔨, K)`-module
  `E` in the sense of Knapp and Vogan, on which `𝔭⁻` acts by zero. Tensor the resolution for
  the pair `(𝔨 ⊕ 𝔭⁻, K)` with `E` and induce to `(𝔤, K)`, as in (2.128a) and (2.128b), printed
  pp. 165–166. By Frobenius reciprocity, the `(𝔤, K)`-maps from the term of degree `q` to `V`
  form `C^q(V; E)`, and the induced differential is `d̄` (see `DolbeaultComplex.md`). Outside
  that scope, with independent actions `σK` and `σ` on `E`, the diagonal action of `K` on such
  a term need not be defined. The Lean proposition does not use this comparison. It works
  directly with the formulas of `DolbeaultComplex` at the broader scope where only `hcov` is
  assumed.
* The homotopy `h` and identity 5 are the Casimir computation of `WignerLemma` adapted to the
  subalgebra `𝔨 ⊕ 𝔭⁻`; they are derived for the Library's conventions.
