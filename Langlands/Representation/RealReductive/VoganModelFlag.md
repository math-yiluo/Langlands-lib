# Real Cartans and compact flags

This module transports the compact flag estimate to a Cartan of the connected compact group `R.compactModel`. A `CompactModelFlag` consists of a flag from `VoganCompactFlag` whose complex Cartan contains the image of that real Lie subalgebra. For a compact Cartan, existence follows by applying `exists_compactFlag` to its commuting image under `compactModelReal`.

`real` is the transported real-linear inclusion into the flag Cartan. The element `point Y` is its value at $Y$ multiplied by $-i$. Thus real parts of adjoint weights at this point equal imaginary parts of the restricted weights at $Y$.

Transport a basis vector back through `compactModelComplex`. Bracket compatibility puts it in the root space for the restricted weight. All roots here are compact since the real compact Lie algebra of the model is the entire real Lie algebra. When the restricted weight is nonzero the root space is a line by `CompactCartanKRootBasis`. Two basis vectors on that line have equal indices by evaluating the corresponding coordinate functional. Thus `crossingSum_simple` applies to these weights, proving `CompactModelFlag.crossing`. This is an internal bridge between the compact group Cartan and the simultaneous eigenbasis used for the degree bound.
