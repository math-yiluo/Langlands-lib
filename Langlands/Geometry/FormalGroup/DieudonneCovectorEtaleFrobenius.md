# Frobenius on the primitive module of an étale finite group

Over a reduced algebra the nilpotent ideal bounding the tail is zero,
so `WittCovector.Full.reducedEquiv` identifies full covectors with
eventually zero covectors. Over a perfect algebra the inverse of
covector Frobenius takes the \(p\)th root of each entry. Transport of
the nilpotent tail ideal preserves its bound.

For a finite reduced algebra over a perfect field, Frobenius is an
injective semilinear endomorphism. The Artinian condition on submodules
forces the descending sequence of images to stabilize, so Frobenius is
surjective. On the tensor square, Frobenius is the tensor of the two
semilinear algebra Frobenius maps. Its injectivity reflects the primitive
condition, giving bijectivity of Frobenius on primitive covectors.
The coordinate algebra of a finite étale group over the field is finite
and reduced, so this applies to its actual primitive module.

On a perfect coordinate bialgebra the Frobenius quotient vanishes.
The augmentation ideal equals its square, since its elements have
\(p\)th roots in that same ideal. Thus `cotangentEquivOfPerfect` is the
zeroth-coordinate cotangent equivalence in this case.

These are the étale Frobenius and cotangent comparisons in Jean-Marc
Fontaine, *Groupes p-divisibles sur les corps locaux*, Astérisque 47–48
(1977), Chapter III, §§1.7 and 3.4 and Proposition 4.3, pp. 130–131,
141–142 and 146–148.
