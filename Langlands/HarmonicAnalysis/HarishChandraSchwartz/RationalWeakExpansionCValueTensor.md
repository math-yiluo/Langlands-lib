# Signed tensor formula for the continued compact c-value

`CExtensionAtSignedTensorStatement` concerns the two signed compact factors
for an irreducible admissible inducing representation, a normalizer lift and
the corresponding lower density package. It takes the whole-operator
continuations of these factors on the transported interior of the joint
convergence domain and its inverse. At a unitary parameter with a supplied
`CExtensionAt` and nonzero values of both factor denominators, the extension
value is the tensor of the two continued factors through
`cCompactSourceChart` and `cCompactTargetMap`. The second factor is
evaluated at the inverse character. The source gamma is part of
`cCompactTargetMap`.

This is the compact continuation of Waldspurger's definition in V.1,
printed pp. 288–289. The tensor and the two compact charts are identified
on the convergence domain by `cCompactFamily_eq_tensor`.
`cExtensionAt_value_eq_signedTensor` tensors the two numerator operators
after inversion of the negative parameter, multiplies the denominators,
and transports both to the literal Levi character group. Their clearing
identity constructs a second `CExtensionAt`. Its value agrees with the
supplied value by `CExtensionAt.value_eq`.
