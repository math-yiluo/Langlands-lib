# Specialization on the conjugated model

The determinant-minus-one branch in AGIKMS v3, §1.8 and §2.3, requires left translation on the source. This module derives a conditional form of the exceptional identity using the nonarchimedean chain of `PositiveEvaluation`. It also identifies the specialization at the trivial character with the untwisted action.

`FiberValue` keeps an intertwiner and both Whittaker functionals over a specified inducing representation. Its equation is `Lift.WhittakerEquation`. Reindexing the three values along the same equality of representations preserves the equation by equality elimination. For a positive line through the trivial character at zero, `lineSource_zero` uses triviality of the twisting character to identify the action with the original one. `Specialization.original` uses this equality for the normalized operator and the two functionals at zero.

`Specialization.original_equation` allows the scalar in the normalization to come from a second Arthur line. It assumes the root lists are permutations and the two L-values and the epsilon value agree on a punctured neighborhood of zero. The scalar comparison then changes the scaling relation into the one needed by `RegularValues.whittaker`. The chain and the Jacquet continuation and normalization inputs of `PositiveEvaluation` are retained. The conclusion is the equation on the untwisted inducing representation.

For `Specialization.exceptional`, let \(D\) be the original parabolic, \(Q\) its conjugate by \(\epsilon\), and \(u\) a self-lift of \(D\). The chain is for the residual lift \(u\epsilon^{-1}\) from \(Q\) to \(D\). The inducing representation of the chain at zero is identified with \(\epsilon\pi\). When starting from the representation on the conjugate Levi, `action_pullback` supplies this equality for its pullback to the original Levi. Write \(R\) for the resulting residual normalized operator, \(\Omega\) for the source functional on the conjugated model and \(\Omega'\) for the target functional. `FiberValue.exceptional` applies `Conjugator.target_translate` and the residual equation to obtain

\[
   (\epsilon.\mathrm{target}\,\Omega')((\epsilon.\mathrm{translate}\,R)f)
       = \Omega(L(\epsilon)f).
\]

The translated operator includes the target identification for the product of lifts. The theorem takes the conjugator and residual data as inputs. It gives the equation for this translated operator and leaves any separate comparison to an independently specified normalized self-intertwiner to be established.
