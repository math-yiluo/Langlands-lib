# Block scalar similitudes

For a family of reversed partner shapes with a common number $m$ of blocks, `label` indexes the blocks by `Fin m`. Each block is nonempty, and reflection in the antidiagonal reverses the labels. Hence repeating a diagonal entry throughout its block commutes with the adjoint, even when the sizes within a shape differ.

`blockScalarHom` uses this algebra map to embed the size-$m$ diagonal similitude group into the block group, keeping the multiplier. Reading one diagonal position per block gives a linear left inverse on the algebras. The closed immersion criterion for algebra maps of similitudes then proves `blockScalar_closed`. Checking the entries on pure tensors gives `baseChangeIso_blockScalar`, the compatibility of the inclusion with scalar extension. These are direct consequences of the block algebra construction.
