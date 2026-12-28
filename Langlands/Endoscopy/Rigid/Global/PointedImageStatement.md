# Image of global rigid localization

`PointedImageStatement` states Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, Corollary 3.8.2 (p. 58). Take a number field with distinguished place embeddings, an admissible tower and a gerbe representing the canonical band class. Fix canonical local extensions, compatible localizing maps and a connected reductive pair $Z\to G$.

The first assertion makes explicit that each global rigid class gives a family trivial at almost all places. The second identifies the image among such families. A family $(x_v)_v$ lies in the image precisely when
\[
  \sum_v \iota_v^{-1}(\overline{x_v}) = 0
  \qquad\text{in } \bar Y_{+,\mathrm{tor}}(Z\to G),
\]
where the sum uses the canonical maps out of the local cocharacter groups. Here $\overline{x_v}$ denotes projection to the local simply connected quotient. `pointedObstruction` implements this composite for each compatible presentation by maximal tori. The global witness must localize to $x_v$ itself at every place. The theorem concerns classes throughout. Unramifiedness of individual cocycles is a separate assertion.
