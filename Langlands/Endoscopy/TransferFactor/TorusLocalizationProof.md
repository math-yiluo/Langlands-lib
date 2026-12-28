# Langlands–Shelstad (6.3.1) for tori

`Langlands.Endoscopy.TransferFactor.Global.torusLocalization` proves `TorusLocalizationStatement`. For any family of embeddings and any family of classes assembled from an adelic cocycle, let $d_v$ be values satisfying `PairsAt` for a fixed global dual element. Only finitely many $d_v$ differ from one, and their product satisfies `HasAdelicTorusValue` for the assembled class and that dual element.

Apply `torusLocalization_of_places` with the proved global duality theorem `globalTorusTateNakayama`. The graph of adelic localization is independent of the chosen embeddings on cohomology. Its finite support property gives the finite set of finite places needed for the product. The only remaining factors come from real places, since complex classes are trivial.

At each finite place `finite_realization` compares the prescribed cup value to the single-place adelic construction via the local Tate–Nakayama class map and the invariant of the completed fundamental cocycle. At each real place `real_realization` uses `realFundamentalClassStatement` and the cocharacter evaluated at $-1$. In both cases the chosen local class is realized with all other finite and real components trivial. The global duality character multiplies these values, giving the asserted product on the original adelic class.
