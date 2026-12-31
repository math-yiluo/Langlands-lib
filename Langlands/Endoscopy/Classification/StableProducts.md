# Stable matching for the provisional product comparison

This module specializes `ProductSeries` to the ordinary Hecke comparison on the globalization from `SimpleLifts.Assembly`. It combines the interfaces in `StableHeckeSquares` and `LateProductTests` with the provisional GL evaluations in `ProductData`.

`Fibre` consists of the actual discrete parts selected by the radius and Hecke class of the embedded block parameter, using the transfer of the given `HeckeSetup`. `StableProducts` requires a single assignment of the finite rows to these parts, with weights given by their multiplicities times their copy counts. For every class expansion of the setup and each test triple it requires one adelic test and one nonzero common scale. The distinguished test is restricted to component zero for an even orthogonal group. On that adelic test two conditions must hold.

* Each discrete character has the expansion `FibreRows.Expands` on the indicated rows.
* `SeparateTransfers` holds for the scaled product of the provisional GL evaluation and the other local factors. This includes the matching requirements for the individual data, the principal comparison input and the proper product inputs.

`Connected` is the first identity in `ProjectedComparison`. Given an `OrdinaryAverage`, `StableProducts.of_average` uses its class expansion to select the tests. It invokes `LateProductTestsStatement` to combine the separate transfers into a stable test. The series assertion of `OrdinaryAverage.evaluates` and `FibreRows.connected` now give the connected identity. `StableProducts.connected` obtains that average from `StableHeckeSquaresStatement` with the Hecke fibre, stable values and stable evaluation statements and the odd-pair condition. Only the ordinary average conclusion is used. In particular the distinguished packet's character relations are not among the inputs to this specialization.

`Connected.projected_of_ne` discharges the entire projected comparison when the kind differs from even orthogonal. This module does not supply an even orthogonal comparison on component one, the arithmetic setup, the individual character expansions or the matching transfers.
