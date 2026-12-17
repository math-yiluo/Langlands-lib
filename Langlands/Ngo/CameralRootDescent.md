# Descent of an open defined on geometric points

`RootDescent.descend` is a scheme-theoretic lemma for the descent step in the twisted form of Ngô's Lemma 2.4.6. It starts with a predicate on maps from spectra of algebraically closed fields to a scheme. Suppose that on each member of an étale cover the predicate pulled back along the cover map is membership in an open with affine inclusion.

Take the union of the images of the local opens in the original scheme. The composite maps are étale and therefore open. A geometric point lifts through an étale map whenever its image lies in the range. Applied first to the cover and then to the composites, this proves both directions of the global criterion. Every ordinary point occurs as the image of a geometric point, by taking an algebraic closure of its residue field. Consequently the global open pulls back on each chart to exactly the original local open. The inclusions are isomorphic over that chart by equality of ranges. Affineness of the inclusion descends by `RelativeLevi.property_of_etaleCover`.

`framed_cover` pulls an étale torsor back along a given morphism, takes a trivializing cover, and refines its members by affine open covers. This supplies the charts and sections for applying the descent lemma.
