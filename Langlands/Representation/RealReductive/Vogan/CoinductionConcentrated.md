# Derived coinduction after a concentrated first stage

Suppose the first right-adjoint complex has cohomology only in degree \(a\). The cohomology of the composite complex in degree \(b+a\) is then represented by the second derived value on the intermediate cohomology in degree \(b\). This is the comparison on a common injective resolution that is needed for the cohomological induction stages in Mœglin–Waldspurger I.7, printed p. 628.

`coinductionConcentrated` removes the split first differential successively until the intermediate cohomology lies in degree zero. The retraction in the coinduced complex is the unique lift of the counit composed with the original retraction. The kernel comparison ensures that each shortened complex still represents termwise coinduction. The degree-zero comparison then gives the second derived value, while composition of the original counits gives the composite derived value.
