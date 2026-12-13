# Cyclic descent for the similitude norm resolution

The test algebra changes from $R$ to $L\otimes_k R$. The cyclic action
is the automorphism of the first factor used by `TensorGaloisPoint`.
The resolution has source
$(P\otimes_K(K\otimes_k R))^\times\times R^\times$ and target
$(K\otimes_k R)^\times$.

The proof cancels the intermediate extension by $K$, exchanges the field
factors, and moves $L$ to the right for the scalar descent theorem.
Each identification intertwines inclusion and the generator, as checked
on pure tensors. Transport and the product lemma of `CyclicUnitDescent`
then give fixed units and Hilbert 90 on source and target. For $R=k$ the
right unit isomorphism reduces the coefficient algebra to a field. For
$R=\mathbb A_k$ the corresponding input is adelic tensor Hilbert 90.
