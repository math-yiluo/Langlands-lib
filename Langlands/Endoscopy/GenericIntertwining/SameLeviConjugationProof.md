# Proof of the conjugation of same-Levi integrals by a Weyl lift

The module proves `sameLeviConjugation : SameLeviConjugationStatement.{u, v}`,
the identity \(L(\tilde x)\circ J = J'\circ L(\tilde x)\) of
`Langlands.Endoscopy.GenericIntertwining.SameLeviConjugationStatement`, for
same-Levi integrals `J : I_Q(π) → I_R(π)` (measure `ν`) and
`J' : I_{Q'}(xπ) → I_{R'}(xπ)` (measure `ν'`), with \(Q'=\tilde xQ\tilde x^{-1}\),
\(R'=\tilde xR\tilde x^{-1}\) and a measure-preserving `φ` with
\(\varphi([v])=[\tilde xv\tilde x^{-1}]\).

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §A.6,
p. 151: the second equality in the proof of Proposition 1.7.2, before
normalization. The paper uses it without separate comment; the argument below
is the change of variables \(u=\tilde xv\tilde x^{-1}\) recorded on the page of
the statement.

## Proof

Both sides are intertwining maps \(I_Q(\pi)\to I_{R'}(x\pi)\). After
`Representation.IntertwiningMap.ext`, `LinearMap.ext` and two `Subtype.ext`,
they are compared on each section `f` and at each point `g`.

1. From `Q.Realizes R π ν J` at \((f, \tilde x^{-1}g)\) (the definition
   `HasWeylIntegral` with representative `1`): a function `K` on
   \((N_Q\cap N_R)\backslash N_R\) with \(K([v]) = f(v\tilde x^{-1}g)\) and
   `HasIntegral π ν K (J f (x̃⁻¹ g))`.
2. From `Q'.Realizes R' (x.act π) ν' J'` at `(L(x̃) f, g)`: a function `H` on
   \((N_{Q'}\cap N_{R'})\backslash N_{R'}\) with
   \(H([u]) = (L(\tilde x)f)(ug) = f(\tilde x^{-1}ug)\) and
   `HasIntegral (x.act π) ν' H (J' (L(x̃) f) (g))`.
3. `ht₀`: since `x.act π` is `π` composed with the continuous group isomorphism
   `x.levi.symm`, `hasIntegral_comp_continuousMulEquiv_iff` (module
   `Langlands.Representation.Plancherel.NestedStandardIntertwiningIntegral`)
   turns the weak integral of step 2 into the weak integral
   `HasIntegral π ν' H (J' (L(x̃) f) (g))` against the smooth dual of `π`.
4. `hHK`: \(H\circ\varphi = K\). On a representative `v`, the defining
   property of `φ`, the formula for `H`, `Lift.Transports.left_eval`,
   `one_smul` and `group` give
   \(f(\tilde x^{-1}(\tilde xv\tilde x^{-1})g) = f(v\tilde x^{-1}g)\).
5. `ht'`: the weak integral pulls back along the measure-preserving `φ`. For
   each smooth dual test `ℓ`, integrability of `ℓ ∘ H ∘ φ` for `ν` is
   `MeasurePreserving.integrable_comp_of_integrable`, and the integral is
   unchanged by `integral_map` together with `hν.map_eq : ν.map φ = ν'`. So
   `HasIntegral π ν (H ∘ φ) (J' (L(x̃) f) (g))`, that is
   `HasIntegral π ν K (J' (L(x̃) f) (g))` by step 4.
6. Uniqueness of weak integrals, `HasIntegral.unique` (module
   `Langlands.HarmonicAnalysis.SmoothWeakIntegral`), applies to the smooth
   representation `π` of `D.M`, whose compact open subgroups are cofinal
   because `D.M` is closed (`Plancherel.StandardIntertwining.compactCofinal`).
   It gives \(J f(\tilde x^{-1}g) = J'(L(\tilde x)f)(g)\). The left side is the
   value of `(h'.left π 1) (J f)` at `g` (`Lift.Transports.left_eval`,
   `one_smul`), which closes the goal.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
