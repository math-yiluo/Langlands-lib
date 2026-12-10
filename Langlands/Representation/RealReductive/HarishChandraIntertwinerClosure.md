# Closures of graphs of Harish-Chandra intertwiners

For two admissible Fréchet representations, the graph of a Harish-Chandra intertwiner is a \((\mathfrak g_{\mathbb C},K)\)-submodule of the Harish-Chandra space of the product. Knapp (1986, Theorem 8.9 and Corollary 8.10) gives group invariance of its closure and recovers the algebraic graph by intersection with that Harish-Chandra space.

The proof transports `LinearMap.graph` along `harishChandraProdEquiv` and applies `topologicalClosure_map_invariant` and `topologicalClosure_map_comap_eq`. Graph stability under each of the compact and Lie actions is the corresponding intertwining identity.
