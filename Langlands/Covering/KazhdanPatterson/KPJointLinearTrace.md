# Ordinary discrete trace after word insertion

`kpJointOrdinaryOperator` is the ordinary split-normalized convolution `kpJointLinearOperator` on `CanonicalL2 K 1`. `kpJointOrdinaryTrace` takes the chosen-basis trace of its compression to the discrete spectrum.

For a selected finite family $f$ and smooth kernel $\varphi$, write $B$ for `kpAmbientTest`, $X_l$ for `ordinaryWordOperator`, and $S_l$ for the joint convolution formed from

* the full compact average of the correlation of $\varphi$, in infinite place coordinates,
* the family `kpJointWordLinear (tameLetters l)` applied to the ordinary finite family extended by spherical units.

Suppose the initial family has the finite matching data, local Schwartz properties and eventual units of `kpJointFiniteData`, `kpJointFiniteSchwartz` and `kpJointFiniteUnits`, with tame places outside the selected set. Assume the inserted full test is continuous and compactly supported. The completion identifications used in $B$ are continuous in both directions and respect the field embeddings. Then `kpAmbientTest.word_global` and `kpAmbientTest.trace_global` give

$$
X_l B = q_l \cdot (d \cdot S_l),\qquad
\operatorname{tr}_{\rm disc}(X_l B) = q_l\, (d\,\operatorname{tr}_{\rm disc}(S_l)).
$$

Here $q_l$ is `jointMomentScale V l`, common to both groups, and $d$ is `kpJointLinearNormalization`, independent of $l$. The trace identity uses homogeneity and makes no trace class assertion.

These formulas derive from the selected convolution and insertion identities. The tensor theorem for finite units gives a locally constant compactly supported finite factor before insertion. Multiplying it by the averaged infinite test along the product assembly gives the required continuity and support for `kpAmbientTest.selected`. The range of $B$ is spherical outside the selected set, so `ordinaryWordOperator.letters` replaces $X_l$ by the ordered letters with scalar $q_l$. Acting on the selected convolution, the letters give exactly $S_l$ by `kpJointFiniteData.linear_integral` and the norm-one formula for `kpJointLinearOperator.apply`. Finally compression is linear and `operatorTrace_smul_any` extracts both factors.
