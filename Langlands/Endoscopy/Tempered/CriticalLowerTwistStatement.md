# Lower-degree twists from the chosen cuspidal classes

`CriticalLowerTwistStatement` supplies the inputs `Exchange`, `Represents` and `Twist` of `HeckeBlockTransfer` from the dual charts used for parameter data and the individual cuspidal representatives of `UnitaryLabels`. This is an internal reduction for transfer from lower standard degrees.

Let \(P\) be a Hecke parameter of degree \(N\) over \(K/F\) with compact additive adele quotient of \(K\). Assume `HeckeDualBlocks.Chart` at almost every good base place. Then \(P\) admits an exchange of places above each base place with the norm and local duality conditions of `Exchange`. Every compatible class of the ambient stage has a family of polynomials representing it in the standard coordinates.

For a lower label \(L\) of degree strictly less than \(N\), suppose both parameters have `UnitaryLabels` and the ambient representative of every relabeled class is isomorphic to the determinant twist of its lower representative by a fixed Hecke character \(\chi\) of \(K\). For any polynomial family representing the lower class, there exists a `Twist` with exactly that input family and with multipliers \(\chi_w(\varpi_w)\) for every \(w\mid v\). If the lower parameter also has dual charts at almost every good place, the input family can be supplied as well.

The global isomorphisms for the relabeling remain hypotheses. The conclusions do not identify a product or Levi transfer with a specified ambient class.
