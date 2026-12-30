# Detecting an apartment after tame extension

Let \(\iota\) be a tame descent embedding for \(G\) over \(l/F\).
Let \(\nu\) be generic for the chosen maximal split torus \(S\) over
\(F\), and write \(\psi\) for its composite with \(S\to G\).
Assume the apartment axioms over both fields. Over the extension assume
that the constructed Lie filtration is adjoint-compatible and that equality
of the lattices at all rational depths determines the building point.
`SplitApartment.exists_apartmentMap_of_graded_emb` shows that
\(z\) belongs to the chosen apartment over \(F\) if the lattices at
\(\iota z\) are graded by \(\psi_l\). Here `Graded` means stability
under all the cocharacter weight projectors in a fixed finite coordinate
system at every rational depth. Genericity over \(l\) is unnecessary.

The proof applies the projection argument of `FacetKPApartment` over the
extension while keeping the Iwasawa decomposition over the ground field.

1. `eq_of_graded` compares two graded points \(y\) and \(u y\) with
   \(u\) in the dynamic unipotent subgroup. At each rational
   depth, \(\operatorname{Ad}(u)\) carries the first lattice to the
   second. Projecting its action on each weight summand back to that
   summand yields the identity. Thus `graded_subset_of_unipotent` gives an
   inclusion of the first lattice into the second. Applying it to
   \(u^{-1}\) gives equality. The assumed separation identifies the points.
2. `graded_smul_iff` transports grading by simultaneous conjugation of
   the cocharacter and translation of the point. It uses
   `weightPart_adjoint_innerIso` and adjoint equivariance of the lattices.
   `graded_apartmentMap` uses `kpLieFiltration_weightPart` of
   `FacetKPApartmentWeights` for an arbitrary cocharacter of the apartment
   torus at every rational depth.
3. Apply the apartment clause of `IsTameDescentEmbedding` to the original
   apartment, with translating element \(1\). Its image lies in an
   apartment \(g A'\) and the extended torus maps into \(gS'g^{-1}\).
   Consequently \(\psi_l\) comes by conjugation from a cocharacter of
   \(S'\). The preceding step proves `graded_emb_apartmentMap`.
4. The ground-field Iwasawa argument `Chart.exists_unipotent_apartmentMap` gives
   \(z=u x\) for \(x\) in the original apartment and
   \(u\in U_\psi(F)\). By `Dynamic.unipotent_baseChange`, \(u_l\)
   belongs to \(U_{\psi_l}(l)\). Equivariance gives
   \(\iota z=u_l\iota x\). Both points are graded, so the first step
   gives \(\iota z=\iota x\), and injectivity gives \(z=x\).

The apartment and equivariance clauses come from the formulation of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Theorem 12.9.2,
in `Langlands.Geometry.Building.TameDescent.BuildingDescent`. The grading
test is a consequence of these clauses and the indicated Lie filtration
and Iwasawa results.
