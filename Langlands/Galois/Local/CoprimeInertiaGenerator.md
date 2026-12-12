# Generators of prime-power images of local inertia

`GeneratesInertiaRange` says that the image of an inertia element generates
the image of a given homomorphism. The generating property is expressed by
lifting each value of the homomorphism to an integral power of the element.

`isCyclic_inertia_range_of_isPGroup` proves that a continuous homomorphism
from absolute inertia into a discrete group has cyclic image if the orders
of its image elements divide powers of an integer coprime to the residue
characteristic. The proof takes a finite Galois restriction kernel inside
the kernel of the homomorphism. At that finite level the kernel of the
tame character is the first lower ramification group. An inertia element
in the kernel of the pulled back character therefore has a
residue-characteristic power in the kernel of the homomorphism.
Coprimality forces that element to act trivially, so the image is a
quotient of a subgroup of the cyclic group of residue units.

`exists_generator_inertia_ranges` applies this result to a sequence of
continuous homomorphisms with decreasing kernels. The elements that
generate a given image form a nonempty closed subset of absolute inertia.
Decreasing kernels make these subsets nested, and compactness supplies
one element that generates every image.
