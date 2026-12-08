# Temperedness on the Harris norm-one slice

`harrisHilbertRepresentation` takes the Hilbert space and continuous group
action from a Harris `RealRepresentation`. Under a positive scalar
character, `finitePart_harrisSimilitude_eq` identifies the finite-vector
spaces for the Cartan fixed subgroup and the Harris stabilizer.

The equivalence `normOneZeroGroupEquiv` acts as the identity on the
underlying similitude points. Unitarity is therefore equivalent on the
two slices. The matrix coefficient functions pull back along the Borel
equivalence, so membership in each \(L^p\) agrees for a measure and its
pushforward. These are precisely the two conditions defining temperedness
in `Tempered` and `HarrisKottwitzRealTests`.
