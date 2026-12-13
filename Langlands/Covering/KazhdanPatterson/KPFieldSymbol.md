# The Steinberg relation on field tori

`KPCommutatorData.fieldSymbol` packages `fieldPairing` over a finite extension $E/F$ as a Steinberg symbol. Bimultiplicativity comes from the two homomorphisms defining the pairing. For the relation $B_E(x,y)=1$ when $x+y=1$, the proof uses the Steinberg group of type $A_2$.

Pull the cocycle of rank $3[E:F]$ back to $\mathrm{GL}_3(E)$ by restriction of scalars. Take section lifts of $\operatorname{diag}(v,1,1)$ and $\operatorname{diag}(x,x^{-1},1)$. The second determinant remains one after restriction, so the commutator is given by the adjusted pairing. By `restriction_diagonal_pair` the three factors reduce to $B_E(v,x)=B_E(x,v)^{-1}$.

The comparison `pullback_rootCorootPowerDefect_of_commutator` identifies the coroot defect in the induced cover of $\mathrm{SL}_3(E)$ with $B_E(x,y)$. By `typeASteinberg_map_defect_eq_rootCoroot`, this same defect is the image of the Steinberg group defect under `typeASteinbergCoverHom`. The latter defect is `TypeAKernel.d` by `typeASteinbergDefect_val_eq_d`, and `TypeAKernel.d_steinberg` makes it trivial for $x+y=1$. Injectivity of the coefficient inclusion gives the relation.
