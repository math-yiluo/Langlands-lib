# Frobenius on the virtual polarization operator

`dualEvaluation` is the rational evaluation pairing attached to an integral identification of one Dieudonné module with the dual of another. If the identification intertwines Frobenius, applying Frobenius to both arguments multiplies the Witt Frobenius of the value by $p$. The proof reduces to pure tensors and uses the formula for Frobenius on the dual together with $VF=p$.

Since rational Frobenius is onto, if $g(Fz)=\sigma(f(z))$, then the lift of $f$ under this duality maps under Frobenius to $p$ times the lift of $g$. `VirtualDatum.frameOperator_frobenius` applies this calculation to the identification through the Cartier dual tower. Pullback by the rational form commutes with Frobenius, so the same identity holds for the frame operator. This calculation requires no symmetry hypothesis on the form.
