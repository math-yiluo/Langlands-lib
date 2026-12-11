# Scaled values under refinement of the inducing blocks

The fixed embeddings of the inducing representations define embeddings of
the coarse induction into the refined induction on both sides of the
intertwiner. The fine parameters are the coarse parameters with the fixed
inner offsets added. When the convergence chambers and normalizing factors
agree as in `RefinementScaledValueStatement`, the intertwining values
scaled by the same entire function of the fine parameter commute with these
embeddings wherever both scaled presentations are regular.

The proof uses the integral square for the unnormalized presentations.
It chooses a normalized presentation on the fine side whose denominator
is nonzero on the image of the relevant coarse chamber. Uniqueness of the
normalized presentation preserves the cleared scaling relation with this
choice. The square for the normalized values on the chamber then extends
to the scaled values by continuation on the compact charts.

This comparison supplies the passage from the refined diagram to the
coarse residue in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§I.6.2 (i), diagram (1), printed pages 619–620.
