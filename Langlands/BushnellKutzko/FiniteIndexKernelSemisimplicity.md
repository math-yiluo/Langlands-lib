# Semisimplicity of complex representations trivial on a subgroup of finite index

A complex representation of a group that is trivial on a subgroup of finite index is
semisimple. This is Maschke's theorem for the finite quotient by the normal core of that
subgroup.

- `isSemisimpleRepresentation_of_forall_eq_one`: a trivial representation is semisimple, since
  every linear complement of a subrepresentation is invariant.
- `isSemisimpleRepresentation_of_trivial_on_finiteIndex`: if `ρ n = 1` for all `n` in a subgroup
  `N` of finite index, then `ρ` is semisimple. The proof applies the published
  `Langlands.FiniteQuotientAveraging.isSemisimpleRepresentation_of_normalRestriction` to the
  normal core of `N`; the order of the finite quotient is invertible in `ℂ`.
- `isSemisimpleModule_of_trivial_on_finiteIndex` is the same statement for the module over the
  group algebra.
- `coind_eq_one_of_normal`: let `N` be a normal subgroup of the ambient group whose elements lie
  in `P` and act trivially under `σ`. Then the coinduction of `σ` from `P` is trivial on `N`,
  because `f(xn) = σ(xnx⁻¹) f(x) = f(x)`.

Smooth finite-dimensional representations of the compact open subgroups in the
Bushnell–Kutzko construction are trivial on a deep unit group of finite index, so these lemmas
supply the complete reducibility used throughout Bushnell–Kutzko (1993), §5.1.
