# Comparing weighted integrals one fibre at a time

`TransferFibresLaws` states the following reduction from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.7.4(ii) and
III.7.5(ii), pp. 401–405.

1. Given `StableFibres`, the auxiliary stable geometric submodule is the sum
   of the submodules over individual stable semisimple fibres.
2. Given such data at each target of `LeviTransfers`, the geometric source
   equals the sum of the individual transfers of these submodules. The image
   hypothesis in `LeviTransfers` is the geometric surjectivity input of I.5.7.
3. For comparison rows the measured identity on the geometric source is
   equivalent to `onFibres`. The descent of the weighted sum in
   `ComparisonInputs` is needed to pass to the individual integrals.
4. Assume the local comparison induction hypotheses on selected rows, the
   equisingular expansions, the regular identity and `FibreDevelopments`.
   Then `EndoscopicWeightedIdentity` holds. The second assertion supplies
   the span needed in the central comparison argument.
5. For a system-dependent family, assume local induction for the selected
   families and the three remaining hypotheses at each system, using
   specialized intermediate rows. Then `EndoscopicWeightedIdentityB` holds.

Here sums of submodules allow finite linear combinations, even when the
parameter space is infinite. The regular identity is an input in both
implications. In the system-dependent argument MW obtain it from III.2.9.
The statement does not construct the parameters, supply the expansions or
prove the nonmaximal coefficient identities assumed in `FibreDevelopments`.
