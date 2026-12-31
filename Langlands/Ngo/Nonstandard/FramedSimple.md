# Simple zeros in line frames

The transversality condition of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7.1 and 8.6.6, concerns sections expressed locally in line frames. This module applies the affine arc criterion to such a section on a scheme $Z$ over a scheme $Y$, with a smooth parameter projection $π:Z\to\operatorname{Spec} A$.

`FramedSimple.locus` is the union over affine open charts admitting a frame of the images of the simple loci for their local equations. For a field-valued point $x$ of $Z$, `mem_locus` proves that the image point belongs to this open if and only if there is a power series arc through $x$ with constant projection $πx$ on which the section has order less than two.

On affine tests `equation_map` computes the pulled-back equation by applying the ring homomorphism to its value in the original frame. Changing frames on an arc multiplies the value by a power of a unit, so its order does not change. An arc through the image of an open chart factors through it because the closed point of the local source lies in its inverse image. Thus `chart_iff` follows from the affine equivalence `SimpleArc.mem_locus` in either direction. Every point admits such a chart by taking an affine refinement of a framed neighbourhood. This gives the global equivalence, independently of any chart or frame choices.
