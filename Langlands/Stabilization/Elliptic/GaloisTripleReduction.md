# The elliptic comparison over extension data from its structural inputs

The module `Langlands.Stabilization.Elliptic.GaloisTripleReduction` proves

```
galoisEllipticTriple_of_structure
  (hOut : UntwistedOutFiniteStatement)
  (hS2 : Coefficient.SemisimpleCentralizerStatement)
  (hP : OuterActionLiftStatement)
  (hI1 : QuasiSplitRealizationStatement)
  (hI2 : DualIsomorphismRealizationStatement)
  (hI3 : InnerRealizationDualStatement) :
  GaloisEllipticTripleStatement
```

Here `GaloisEllipticTripleStatement` (module `Langlands.Stabilization.Elliptic.GaloisTriple`)
is the comparison of Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51
(1984), §§7.1–7.6, pp. 629–631, between elliptic data inside the Galois form of a matrix
L-group and quasi-split endoscopic triples. It is stated for a number field `F` and a matrix
L-group `L` over `Γ = Gal(F̄/F)` that carries a dual model `M0 : DualModel F G L` of a
quasi-split group `G` over `F`. It makes three assertions.

1. For each datum `D`, the outer automorphism group `Out(D)` is finite and some triple has `D`
   as its underlying datum.
2. Every dual isomorphism `x` between the data of two triples `A` and `B` is realized by an
   isomorphism `e : A.H ≅ B.H` of the quasi-split groups.
3. For two such realizations `(e, x)` and `(e', x')`, `e'` is `e` followed by an inner
   automorphism over `F̄` exactly when `x' x⁻¹` lies in the inner kernel `B.D.outKernel`.

`galoisEllipticTriple_comparison` in `GaloisTripleComparison` gives finiteness and
the two assertions for existing triples using `hOut`, `hI2` and `hI3`. The proof
combines them with `GaloisEllipticDatum.exists_triple`, which uses `hS2`, `hP` and `hI1`.

## Finiteness of `Out`

`ExtensionDatum.out_finite` (module `GaloisDatum`) derives finiteness of `Out(D)` from
`UntwistedOutFiniteStatement`, given that the ambient dual group `L.dual` is algebraic and
reductive. The fields `M0.algebraic` and `M0.reductive` of the dual model supply both facts.

## The dual group of a datum

Write `Ĥ = D.dual` for the fibre over `1` of the subgroup `D.group ≤ GL_n(ℂ) × Γ`. By the datum's
field `dual_eq`, `Ĥ` is the identity component of the centralizer of the semisimple element `s`
in `L.dual`. `ExtensionDatum.dual_structure` applies `Coefficient.SemisimpleCentralizerStatement`
to the algebraic, connected, reductive group `L.dual` and to `s`. This shows that `Ĥ` is Zariski
closed and has no nontrivial normal subgroup of unipotent matrices. `Ĥ` is connected as an
identity component. `ExtensionDatum.isClosed_group` and `ExtensionDatum.isClosed_dual` show that
`D.group` and `Ĥ` are closed in the classical topology, because `D.group` is closed in the
closed group `L.group`.

## Existence of a triple

The group `D.group` maps onto `Γ` and has fibre `Ĥ` over `1`, and its elements over some open
subgroup of `Γ` act on `Ĥ` by inner automorphisms (the field `outer_open`). Together with the
structure of `Ĥ` above, these are the hypotheses of `OuterActionLiftStatement`. It gives a
continuous homomorphism `c : Γ → GL_n(ℂ)` whose values normalize `Ĥ`, such that each `x` in
`D.group` acts on `Ĥ` by conjugation by `c(x₂) h` for some `h ∈ Ĥ` depending on `x`.

The subgroup `Γc = UnitaryNonsplit.twisted Ĥ c hnorm` of `GL_n(ℂ) × Γ` consists of the
pairs `(g, σ)` with `g c(σ)⁻¹ ∈ Ĥ`. Here `hnorm` says that the values of `c` normalize `Ĥ`.
The fibre over `1` is `Ĥ` by `UnitaryNonsplit.mem_twisted_one`, and
`UnitaryNonsplit.lift_mem_twisted` gives `(c(σ), σ) ∈ Γc` for every `σ`. As a matrix L-group it is
classically closed, being the preimage of the closed set `Ĥ` under the continuous map
`(g, σ) ↦ g c(σ)⁻¹`. It has the continuous homomorphic section `c`, and its dual group `Ĥ` is
algebraic and reductive. `QuasiSplitRealizationStatement` therefore gives a quasi-split group
`H` over `F` with a dual model in `Γc`. The resulting triple has
`galoisGroup = Γc`. Its outer compatibility with `D` is the lift property of `c`,
with the element `(c(x₂), x₂)` of `galoisGroup` (`GaloisEllipticDatum.exists_triple`).

Thus the existence argument (Kottwitz 1984, §7.6) uses a continuous homomorphic lift of the
outer action of `Γ` on `Ĥ`. It imposes no splitting condition on `D.group` over `Γ`.
