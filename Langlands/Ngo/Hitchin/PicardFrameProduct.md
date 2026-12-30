# Multiplication of the local classes of open sections

Use the setting of `PicardFrameExtension`, with the centralizer also
affine over its base. At each point `localLabelGroup` equips the local
Grassmannian with its commutative group structure from contracted
products. The family `frameFamily` of a section over the complement
of a finite set of closed marks records its puncture classes on the
marks and the identity elsewhere.

Let \(T\) be a contracted product of two Picard torsors \(B,F\), with
quotient map \(q:B\times F\to T.Q\) over the family curve. For sections
\(w,v\) over the same complement, `frameFamily_product` gives

\[
  \operatorname{frameFamily}(T.Q,q(w,v)) =
  \operatorname{frameFamily}(B,w)\operatorname{frameFamily}(F,v).
\]

To compute at a mark, first pull back the quotient map to the disc.
Under pullback adjunction, the puncture point of a restricted torsor
maps back to the original puncture section with its structure map
rewritten over the curve. Applying `TwistBaseChange.point_binary`
shows that the puncture point for \(q(w,v)\) is the image of the
two puncture points by the pulled back map. Transport the contracted
product along the canonical group comparison for the disc. The
formula for multiplication on representatives, `Loop.Picard.mul_mk`,
now gives `discFrameClass_product`. Off the marks the asserted equality
is the identity law.
