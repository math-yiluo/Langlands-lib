# Inducing the blockwise image factorizations

In the diagram of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l'École Normale Supérieure 22 (1989), §I.8 and
§I.11, each segment reversal factors through its image. A model for this
image identifies the range restriction with a surjection to the model and
the range inclusion with an injection back into the target.

`inducedBlockMap` twists the maps on each block by the same respective
determinant characters and applies normalized product induction. Twisting
leaves the block maps unchanged as linear maps. The induced map therefore
acts on the compact restrictions by the fixed tensor product of the block
maps at each point. The tensor product preserves surjections and injections
over \(\mathbb C\), and normalized induction preserves these properties.
Induction also preserves composition, so the surjection and injection can
be induced separately.
