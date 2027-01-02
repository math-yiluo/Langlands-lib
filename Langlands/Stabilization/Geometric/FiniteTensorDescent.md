# Descent along a central projection at the added places

The tensor comparison `Presentation.TensorChange` in `UnipotentTensorChange`
has a map on added tests. When this map is pullback along a central
extension, `FiniteTensorPullback` shows how to retain finite Hecke tests.
Here `GlobalCentralExtension.finiteHecke_descent` gives the reverse
direction for compatible central data.

Let $q:H\to G$ be a global central extension. At the places $W$ require
that the inverse image of the chosen torus of $G$ lie in that of $H$
(`ReflectsTorus`) and that each element of the latter project into the
former with the same character value (`ProjectsCharacter`). Both conditions
refer to the points of each component. The injectivity of the torus
embedding makes the character comparison valid for any identification of
the projected element.

A finite Hecke test on $H$ is constant on the fibres of the map on points.
Indeed the component indices of two lifts coincide, and their quotient
is a torus element projecting to the identity. Its character value is one.
Choose one lift of every point to define the descended function. A lift
of a downstairs torus element belongs to the upstairs torus, giving the
required inverse character equivariance. The continuous open surjection
on points carries the open inverse images defining local constancy to the
corresponding open sets downstairs. Openness also places any lift of a
point of the closed support in the closed support upstairs. Projecting a
compact set of representatives for that support proves compactness modulo
the downstairs torus. Surjectivity gives uniqueness.

`TensorChange.Projection.lift` applies this result to an added test in the
finite Hecke space of the common group. If the downstairs presentation
contains the finite Hecke space, a finite test in that presentation maps
to the prescribed one.
