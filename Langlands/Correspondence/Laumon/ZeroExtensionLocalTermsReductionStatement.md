# Local terms of an extension by zero from the well-definedness of the local terms

The module `Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsReductionStatement`, namespace
`Langlands.Henniart.Laumon`, defines one proposition:

- `ZeroExtensionLocalTermsReductionStatement`: `LocalTermsStatement` implies
  `ZeroExtensionLocalTermsStatement`, both in the same universe `u`. Both are propositions of
  `Langlands.Correspondence.Laumon.EulerPoincare`.

The file states the implication and does not prove it. It imports `Langlands.MathlibBase` and
`Langlands.Correspondence.Laumon.EulerPoincare`.

## The two propositions

Let `X` be a smooth integral curve over a finite field `k` of characteristic different from `ℓ`,
separated and of finite type, with coefficients `ℚ̄_ℓ` (`PadicAlgCl ℓ`).

- `LocalTermsStatement` (Laumon (2.2.1), pp. 155–156): for every bounded constructible complex
  `K` on `X`, the generic stalks of the cohomology sheaves are finite-dimensional, the signed sums
  defining `r(K)`, `s_z(K)`, `r_z(K)` and `χ_c(X_k̄, K)` are finite, every cohomology sheaf is
  lisse on a nonempty open, the Swan term of a cohomology sheaf at a point is the one computed on
  any nonempty open where the sheaf is lisse, on a nonempty open where all cohomology sheaves are
  lisse `r_z(K) = r(K)` and `s_z(K) = 0` at its closed points, and `a_z(K) ≠ 0` for only finitely
  many closed points `z`; moreover, for a lisse sheaf on a nonempty open and a closed point, a
  completion datum at the point exists and the Swan conductor does not depend on the datum used
  to compute it.
- `ZeroExtensionLocalTermsStatement` (Laumon (2.2.1), p. 155, applied to `j_!F`, with the
  boundary terms of Théorème (2.2.1.2), p. 156): for a nonempty open `U` of `X` with inclusion
  `j` and a lisse sheaf `F` on `U`, `r(j_!F) = rank F`; at a closed point `z ∈ U`,
  `r_z(j_!F) = rank F` and `s_z(j_!F) = a_z(j_!F) = 0`; at a closed point `z ∉ U`,
  `r_z(j_!F) = 0`, `s_z(j_!F) = sw_z(F)` and `a_z(j_!F) = rank F + sw_z(F)`; and
  `χ_c(X_k̄, j_!F) = χ_c(U_k̄, F)`.

## Source and provenance

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, literature id `laumon-1987-fourier-weil`: (2.2.1),
p. 155, defines for a `ℚ̄_ℓ`-sheaf `F` on a smooth connected curve the generic rank `r(F)`, the
rank `r_x(F) = dim F_x̄` at `x`, the Swan conductor `s_x(F)` of the local monodromy at `x` and
`a_x(F) = r(F) + s_x(F) − r_x(F)`, notes that they depend only on `F | X_(x)` and not on the
choices of geometric points, and extends them to `D^b_c(X, ℚ̄_ℓ)` by additivity. Théorème
(2.2.1.2), p. 156, is the Grothendieck–Ogg–Shafarevich formula
`χ(X ⊗ k̄, K) = χ(X ⊗ k̄, ℚ̄_ℓ) · r(K) − Σ_x deg(x) · a_x(K)` for projective `X`; for
`K = j_!F` the values above make its sum run over the closed points `z` off `U`, with
`a_z(j_!F) = rank F + sw_z(F)`.

Provenance: derived. Laumon does not write out the values for `j_!F`; they are the definitions of
(2.2.1) evaluated on `j_!F`. The implication isolates what this evaluation needs from the
well-definedness of the local terms. The cohomology
sheaves of `j_!F` are lisse on `U`, where `H^0(j_!F)` restricts to `F` and the others vanish; the
terms at a closed point of `U` are then the clause of `LocalTermsStatement` for an open on which
all cohomology sheaves are lisse, and the Swan term at a closed point off `U` is the one computed
on `U`. The generic rank, the vanishing of the stalk rank of `j_!F` off `U` (the stalks of an
extension by zero vanish off the open) and `χ_c(X_k̄, j_!F) = χ_c(U_k̄, F)` (compact-support
cohomology of `X` composed with `j_!` is compact-support cohomology of `U`) use nothing from
`LocalTermsStatement`.

## Scope

Compilation and `#print axioms` confirm that the module elaborates, that
`ZeroExtensionLocalTermsReductionStatement` is a proposition, and that only the standard axioms
are used. They do not establish the implication.
