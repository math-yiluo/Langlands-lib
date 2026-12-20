# Uniqueness by restriction to the regular orbit

`KostantPair.dominant_orbit` uses `lieSectionOrbit_properties` for the smooth
split orbit and `FramedMap.dominant` to transfer schematic dominance to the
outer form. The structure map to the spectrum of the field is flat. Affineness
of the acting group and parameter scheme and separatedness of the Lie scheme
give quasi-compactness of the twisted orbit map.

`extension_unique_of_dense_orbit` factors the orbit map through the regular
open. Surjectivity onto the open transfers quasi-compactness to its inclusion
by taking images of compact sets. The kernel of the inclusion lies in the
zero kernel of the orbit map. On the open, `existsUnique_sectionTransport`
identifies the restrictions of any two extensions. Flatness of the source,
from smoothness of the section group, and separatedness of the target,
from affineness of the stabilizer, allow `SchematicHomEquality.pullback_injective`
to recover equality on the entire Lie scheme.

Finally `twistedCentralizerComparison` supplies an equivariant morphism by
descent, and `twistedRegularComparison` identifies its restriction as canonical
transport. The uniqueness just proved shows that every extension equals it.
