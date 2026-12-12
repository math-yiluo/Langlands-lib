# Continued Borel constant term for compact-finite sections

`KPCoverKFiniteConstantTermStatement` restricts the [smooth Borel formula](KPCoverSmoothCocycleStatement.md)
to the section class of [`KPCoverEisensteinInstanceStatement`](KPCoverEisensteinInstance.md).
The data include a number field \(K\), the adelic Kazhdan–Patterson cover \(E\) of
\(\mathrm{GL}_r\) with its rational splitting and local topologies, an injective character
\(\varepsilon\) of the roots of unity and a covolume-one additive Haar measure on the adeles.

For fixed data, `WeilHilbertSymbol.KPCoverKFiniteConstantTerm` takes a character \(\omega\)
satisfying `IsKPNumberFieldEisensteinCharacter` with real exponent \(l\) and a section
\(f\in\mathcal F_0(\omega)\). The extra premise `IsInfiniteSubgroupFinite` says that the
right translates of \(f\) by the preimage of `kpArchimedeanCompact K r` span a
finite-dimensional complex vector space. Only the initial section carries this premise.

Let `EP` continue the flat Eisenstein family through \(f\) and let `M' w` continue the
intertwiner with its flat twist removed. The continuation predicates require agreement with
the defining expressions for sufficiently regular real parts. Each evaluation is meromorphic
on \(\mathbb C^r\) with the specified open dense holomorphy domain `DP` or `DM w`.
For every \(g\in E\) and \(\nu\in D_P\cap\bigcap_w D_M(w)\), the assertion is

\[
 C_B(\mathrm{EP}(\nu))(g)=\sum_{w\in S_r}[\mathrm{M}'(w,\nu)]_{w\nu}(g).
\]

Here `borelConstantTerm` uses the iterated unipotent averages and `flatBorelFamily` restores
the height twist at \((w\nu)_i=\nu_{w^{-1}(i)}\). This is the compact-finite specialization
of the continued form of the Borel expansion in Kazhdan–Patterson, *Metaplectic forms*,
Proposition II.1.2, as in Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, (6.17) and §8.5 for the Borel subgroup.

`kpCoverKFiniteConstantTerm_of_smoothConstantTerm` proves this restriction by applying
`KPCoverSmoothConstantTermStatement` to the same section and continuation data. The module
leaves the unrestricted premise of this implication as a hypothesis.
