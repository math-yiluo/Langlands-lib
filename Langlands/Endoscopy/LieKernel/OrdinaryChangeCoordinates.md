# Coordinates for the changed diagram

This module derives the inputs of `Diagram.transport` from `KernelChangeStatement` and compatibility of both triples of kernels in `LieTrace.OrdinaryGeometry`. `change_regular_cartan` extracts preservation of regularity and of the original Cartan subspace from the restricted linear equivalence in the kernel change statement.

For an ordinary diagram, `exists_transport_coordinates` first takes the Cartan identifications given by compatibility for G and S, and for H and S. In each case the two sets of Fourier data give the same linear map by `RegularChart.induces_unique`. Both maps send the original point to the specified point of S. Apply `cartan_intertwine` at these points. The two changed source vectors therefore map to the same changed target vector. `RegularChart.induces_move` recovers their coordinates on the original tori and verifies both target equalities. Regularity is obtained for all three points.
