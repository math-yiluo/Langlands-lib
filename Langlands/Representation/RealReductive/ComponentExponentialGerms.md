# Exponential germs of central component sums

`componentCartanSlice` views the ambient exponential of a real Cartan element
as an element of the identity component. `HasCentralComponentSum.hasCartanExponentialGerms`
asserts that, for a group of inner type, a function given by a central component
sum inherits Cartan exponential germs from the function on the identity component.
The infinitesimal character is `componentCharacterPullback` of the connected one.

First the Lie equivalence to the identity component carries a theta-stable
Cartan to a theta-stable Cartan, since it intertwines the two Cartan involutions.
`hasExponentialGerm_componentCartanSlice` uses compatibility with the exponential
and the equality of the adjoint actions to pull the connected germ back along
this equivalence. `representsCartanCharacter_identityComponent` transfers its
exponents. Compact conjugation also preserves theta-stability. Applying the
same argument on the conjugate Cartan and using `RepresentsCartanCharacter.conj`
gives the result for a single compact conjugate.

Finally, local vanishing gives the zero germ. In the other case translate the
regular point back to the identity component by the inverse central element.
This preserves regularity and the adjoint action. Openness of the regular set
allows use of the component formula on the exponential chart near zero.
Closure under finite sums and scalar multiplication gives the asserted germ.
