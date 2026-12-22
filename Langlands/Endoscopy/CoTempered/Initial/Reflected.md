# Character of the conjugate dual segment

The paired segments in the ordinary parameter in AGIKMS §7.3 contribute opposite twists. For the model character of `Initial.StandardShape`, `InitialOrdinary.reflectedTerm` proves that conjugate duality negates the doubled midpoint while preserving the label and length, assuming the indicated invariance of the Weil trace.

The character of the reflected representation evaluates the original character on the inverse of the conjugated Weil element and the inverse Deligne element. This follows by taking the trace of the transposed inverse in both choices of the lift. The half-norm becomes its inverse. To preserve the Deligne trace, `slReverse` constructs a determinant-one matrix intertwining each complex $\mathrm{SL}_2$ element with its inverse. Applying the representation and taking traces gives `arthurInv`.

For a Weil representative trivial on the Deligne factor, `blockDual` obtains the required trace invariance from conjugate self-duality of its Weil–Deligne representation. The diagonal term in the definition of the Weil action then acts trivially.
