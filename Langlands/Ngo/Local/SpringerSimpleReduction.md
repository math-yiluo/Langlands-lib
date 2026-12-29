# The affine Springer fibre at discriminant order zero or one

Let \(G\) be split pinned reductive over \(k\) in `GoodCharacteristic` and
let \(K/k\) be a field extension. Use a `SpringerComparison` for the adjoint
action, characteristic map and Kostant section. Suppose the root discriminant
of the disc parameter \(a\) has order at most one in \(K[[t]]\), with the
zero series assigned infinite order.

`SpringerSimpleReductionStatement` asserts that \(a\) is generically regular
and the regular inclusion in the affine Springer fibre is bijective on
every commutative \(K\)-algebra. The full fibre is naturally isomorphic to
the local Picard functor, intertwining the action with multiplication. Its
nonregular complement has `complementDimension` equal to \(\bot\).

If \(K\) is algebraically closed, the cameral algebra is finite as a module
over \(K[[t]]\) and the Lie defect dimension \(\delta\) vanishes. The fibre
admits an ind-scheme presentation by finite type stages. Every presentation
has dimension zero, strictly greater than that of the nonregular complement.
A geometric generic cameral lift exists, and each such lift has free Weyl
orbit and conductor equal to the discriminant order.

This is a derived case of the local geometry in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.2 (p. 40), Lemma 3.3.1 (p. 42), Propositions
3.7.1 and 3.7.5 and Corollary 3.7.2 (pp. 46–47). The regularity criterion
for integral Lie elements gives access to the regular orbit even when the
closed point is on the discriminant. In the geometric case the formula
\(2\delta+c=d\) then forces \(\delta=0\) and \(c=d\).
