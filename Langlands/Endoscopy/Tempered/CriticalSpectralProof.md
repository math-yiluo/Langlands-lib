# From supplementary vanishing to empty simple fibres

`criticalSpectral` applies `CriticalKernelStatement` to the seed lift and uses the enumeration to select the index. At the Hecke coordinates of `E.linear assembled deg`, the resolutions supply traceability and boundedness for `FamilyTracesStatement`. Its conclusion gives a model, surjectivity at the lifted datum and a presentation for each subsequent choice of component forms.

For each permitted index, transport the kernel test along `KernelCoordinates`. Apply `FamilyPlaceStatement` with this kernel condition, the bounded presentation, the leading orbit probes and finite interpolation. The two member maps agree by definition. This gives an expansion with `FamilyPlace.Ready` and a vanishing implication.

Rewrite the hypothesized comparison using the formula for the grouped left side. Vanishing now applies to every coefficient. A point of any simple fibre would define an index of the presentation. The same coefficient there is strictly positive by the grouped trace result and finite multiplicity from the resolutions. This contradiction proves emptiness.
