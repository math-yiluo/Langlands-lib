# Quadratic CM fields with prescribed splitting

For a totally real number field `K`, `CM.AuxiliaryField K` records a quadratic
CM extension `E/K` and the two radical witnesses of `ProductCMTorsion` at
primes of distinct residue characteristics. It provides a place `p` for the
sign correction in `Radical.globalize` and proves `torsion_eq_two` by the
two-prime criterion. The definition `Split v` asks for every completion
of `E` above `v` to have degree one over `Kᵥ`.

`AuxiliaryField.exists_split` constructs such data splitting at **every**
place of any prescribed finite set `S`. This is an arithmetic construction
for the auxiliary orthogonal planes. It allows the next plane to split at
all places where an earlier one ramifies.

## Construction

Choose a rational prime below none of the places in `S` and lift it to a
place `p` of `K`. Repeat with `p` adjoined to `S` to get `q`. At each of
`p` and `q` prescribe a ball about a uniformizer on which the order is one.
At each place of `S` prescribe the interior of the set of squares. This
contains one by the inverse function theorem for the squaring map, whose
derivative at one is nonzero even in residue characteristic two.

Apply `Global.exists_totallyComplex_quadratic_disjoint_with_root` with the
bottom intermediate field. The resulting radicand `a` is nonzero by its
order at `p`, and its square root `r` in the totally complex quadratic
extension furnishes both radical witnesses. The extension is CM since
`K` is totally real. The root generates it because conjugation negates
`r` and fixes `K`, and the degree is prime. At each place of `S` there is
already a square root in the base completion, so the local degree is one
by `Arithmetic.KummerRadical.finrank_adicCompletion_eq_one`.
