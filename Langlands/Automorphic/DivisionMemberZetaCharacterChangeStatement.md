# Change of additive character in the local zeta integrals of a summand

`Langlands.Automorphic.DivisionHeckeClass.DivisionMemberZetaCharacterChangeStatement`
concerns a finite place `w` of a number field `E` and two nontrivial unitary additive
characters `ψ`, `ψ'` of `E_w`. For the unit group `G' = Aˣ` of a central division algebra
`A` of degree `n = r + 1`, the proposition supplies a nonzero rational function `M` for
use with every irreducible summand `T` of `L²([G'])` and every additive Haar measure on
`E_w ⊗[E] A`. Given continuations `R`, `R'` satisfying `IsMemberZetaPair` for `ψ`, there
is a nonzero constant `λ` such that `R`, `RatFunc.C λ * M * R'` satisfy `IsMemberZetaPair`
for `ψ'` with the same measure. The direct continuation `R` is the same in both pairs.

## Mathematical origin

Write `ψ'(x) = ψ(ax)` with `a ∈ E_wˣ`, using local additive self-duality. By linearity of
the reduced trace the Fourier transform for `ψ'` is `y ↦ Φ̂(ay)`, where `Φ̂` is computed
for `ψ` and the given Haar measure. Put `z = ay` in the dual zeta integral with
unshifted parameter `u`. The additive change of variables contributes `|a|^(-n²)`.
The reduced norm contributes `|a|^(-n(u − n))` in the additive-measure integrand.
Since `f̌(a⁻¹z) = f(z⁻¹a)`, the central action on `T` contributes its scalar `ω_T(a)`.
Thus the dual zeta integral is multiplied by `ω_T(a)|a|^(-nu)`.

At `u = s + (n − 1)/2`, with the normalized absolute value
`|a| = q_w^(-ord_w(a))`, the factor is `λ M(q_w^(-s))` with
`λ = ω_T(a)|a|^(-n(n − 1)/2)` and `M = X^(-n ord_w(a))`. The substitution and nonzero
scalar preserve integrability on the right half-plane. The monomial has no poles
there at the nonzero spectral points `q_w^(-s)`. The constant may depend on the
summand, while the monomial depends only on the place, degree and two characters.
This is the change-of-character formula of Deligne–Kazhdan–Vignéras, B.1.e,
expressed for the dual zeta continuation with the Haar measure held fixed.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, 1984, B.1.e, printed p. 80.
- R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, 1972, §3 and
  Theorem 3.3, printed pp. 29–31.
- A. Weil, *Basic Number Theory*, 2nd ed., 1973, Chapter II, §5,
  Theorem 3 and its corollary, printed pp. 39–41.
