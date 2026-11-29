# Inertia of echelon two from semiabelian reduction

`Langlands.AbelianScheme.StrictHenselianSemiabelianEchelonTwoStatement` is
the implication "semistable reduction implies inertia of echelon two" of
Grothendieck's Galois criterion of semistable reduction, SGA 7 I,
Exposé IX, Proposition 3.5, (i) ⇒ (iv), stated over a strictly Henselian
discrete valuation ring. The module states the proposition and does not
prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with
  separably closed residue field (`IsSepClosed (ResidueField W)`), that is,
  a strictly Henselian discrete valuation ring;
- a fraction field `L` of `W` (`IsFractionRing W L`);
- an abelian scheme `A` over `Spec L`, that is, an abelian variety over
  `L`;
- a Néron model `N : NeronModel W L A` (from
  `Langlands/AbelianScheme/NeronModel.lean`), with its generic
  identification;
- a natural number `ℓ` with `Fact ℓ.Prime` and `IsUnit (ℓ : W)`, so that
  `ℓ` differs from the residue characteristic of `W`.

The hypothesis is `N.HasGeometricSemiabelianReduction`, the predicate of
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`: the
identity component of the geometric special fibre of `N`, over the
algebraic closure of the residue field of `W`, is an extension of an
abelian variety by a split torus, the torus being the scheme-theoretic
kernel of a smooth surjective homomorphism onto the abelian variety.

The conclusion holds for every algebraically closed field `Ω` in universe
`u`, every geometric point `s : Spec Ω ⟶ Spec L`, every family `hu` of
invertibility witnesses for the powers of `ℓ` in `Γ(Spec L, ⊤)`, and all
`g` and `h` in `FundamentalGroup s (geometricFiberFinite s)`. Writing `ρ`
for
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu`, the action on the rational `ℓ`-adic Tate module
`V_ℓ(A)` from `Langlands/AbelianScheme/Tate/PrimeMonodromy.lean`, it says

`((ρ g).toLinearMap - 1) * ((ρ h).toLinearMap - 1) = 0`,

the product being composition of `ℚ_ℓ`-linear endomorphisms of `V_ℓ(A)`.
That is, the finite étale fundamental group of `Spec L` acts on `V_ℓ(A)`
unipotently of echelon two.

## Unipotence of echelon two

For a group `G` acting linearly on a module `U`, the two following
conditions are equivalent:

1. there is a submodule `U'` of `U`, stable under `G`, such that `G` acts
   trivially on `U'` and on `U / U'`;
2. `(g - 1) (h - 1) = 0` on `U` for all `g` and `h` in `G`.

If `U'` is as in 1, then `(h - 1) U ⊆ U'` and `g - 1` vanishes on `U'`,
which gives 2. Under 2 the invariants `U^G` serve as `U'`. The source states
condition (iv) in the first form; the Lean conclusion is the second.

## Relation to the sources

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX
(Lecture Notes in Mathematics 288, 1972), in the registered transcription:

- Proposition 3.5 (critère galoisien de réduction semi-stable): for a trait
  `S`, the abelian variety `A_K` has semistable reduction (i) if and only if
  (iv) the inertia group `I` acts on `U = T_ℓ(A(K̄))` unipotently of
  echelon 2, that is, there is a submodule `U'` of `U` stable under `I` with
  `I` acting trivially on `U'` and on `U / U'`. The proof passes to the
  Henselian trait (3.4.0). Write `V = U^I` for the fixed part, `W` for the
  toric part and `⊥` for the orthogonal under the form (2.5.1) of a
  polarization (notation (2.5.3)), and `α`, `μ`, `λ` for the abelian,
  toric and unipotent ranks of the identity component of the special fibre
  (2.1.9). The diagram of inclusions (2.5.4) gives `rank V / W = 2α` and
  `rank V^⊥ / W = 2λ`. Under (i), `λ = 0`, so `V^⊥` and the toric part `W`
  have the same rank. The toric part lies in `V ∩ V^⊥` (the inclusion
  (2.4.6) of the orthogonality theorem 2.4), so `V^⊥ ⊗ ℚ_ℓ = W ⊗ ℚ_ℓ` is
  contained in `V ⊗ ℚ_ℓ`; this is condition (ii) after tensoring with
  `ℚ_ℓ`. The proof of 3.5 then reads (iv) as the triviality of the action of
  `I` on `U / V`, which by duality is the triviality of the action of `I`
  on `V^⊥`, that is, `V^⊥ ⊂ V`. Thus (ii) gives (iv) for the action on
  `U ⊗ ℚ_ℓ`.
- Remarque 3.5.1: conditions (ii) and (iv) depend only on the action of `I`
  on `U ⊗ ℚ_ℓ`.

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.4, Theorem 6,
printed p. 184 (PDF p. 191), state the same equivalence: `A_K` has
semi-abelian reduction over `R` if and only if (b) there is a submodule
`T'` of `T_ℓ(A_K(K_s))`, stable under the inertia group `I`, with `I`
acting trivially on `T'` and on `T / T'`. They refer to SGA 7 IX 3.5 for
the proof. Their inertia group is `I = Gal(K_s/K^sh)` (§7.4, printed
p. 183).

The translation to the Lean data is as follows.

- When `W` is strictly Henselian it is its own strict henselization, so
  `L = K^sh`. For a geometric point of `Spec L`, the finite étale
  fundamental group of `Spec L` is the absolute Galois group `Gal(L_s/L)`,
  which is the inertia group `I` of the sources, acting on the Tate module
  of `A`.
- The source's module is the integral Tate module `U`; the Lean conclusion
  is on `V_ℓ(A) = U ⊗ ℚ_ℓ`. The identity `(g - 1) (h - 1) = 0` on `U`
  extends to `U ⊗ ℚ_ℓ` by linearity, as in Remarque 3.5.1.
- The conclusion is asked at every geometric point of `Spec L`. The actions
  at two geometric points are conjugate, so the condition at one point is
  equivalent to the condition at all of them.
- The hypothesis is the geometric form of semistable reduction. Since the
  residue field of `W` is separably closed, a torus over it is already
  split, and whether the identity component of the special fibre is an
  extension of an abelian variety by a torus does not change over the
  algebraic closure.

The source proves the criterion for every trait. The Lean statement is the
case of a strictly Henselian trait, in the direction (i) ⇒ (iv). The
converse direction (iv) ⇒ (i), with the same data and the same action, is
the proposition `StrictHenselianEchelonTwoSemiabelianStatement` of
`Langlands/AbelianScheme/StrictHenselianEchelonTwoSemiabelianStatement.lean`.
