# Half-integral segments as Zelevinsky segments

`Langlands.Endoscopy.CoTempered.HNTSegmentBridge` relates the two encodings of the
segments of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3, §6.4,
Definition 6.4.1, p. 109) that the Library uses:

- `HalfSegment Λ` (module `Langlands.Endoscopy.CoTempered.HighlyNonTempered`) records a
  segment $[x,y]_\rho$, $x,y\in\tfrac12\mathbb Z$, $y-x\in\mathbb Z_{\ge0}$, by an abstract
  class `ρ : Λ`, the doubled midpoint `mid` $=x+y$ and the length `len` $=y-x+1$;
  `HalfMultisegment Λ` is a multiset of them. The multisegments `HalfMultisegment.gl`,
  `HalfMultisegment.doubled` and `HalfMultisegment.hnt` of Definition 6.4.1 are built from
  `HalfSegment.translate ρ a b j`, the segment of doubled midpoint $b-1-2j$ and length
  $a$.
- `Segment T` (module `Langlands.Representation.Classification.Segments`) records
  Zelevinsky's segment $[\sigma,\nu^{\ell-1}\sigma]$ by its actual supercuspidal beginning
  $\sigma$ (a `CuspidalDatum T`) and its length $\ell$. The module
  `Langlands.Endoscopy.CoTempered.HNTSegments` builds `HighlyNonTempered.centeredSegment`,
  `glMultisegment`, `upperHalf` and `multisegment` on it.

All declarations below are in the namespace `Langlands.Endoscopy.CoTempered`.

## Definitions

For a map `f : Λ → CuspidalDatum T`, giving the actual supercuspidal class of each
abstract class:

- `HalfSegment.toSegment f s` is `centeredSegment (f s.ρ) s.len (s.mid / 2)`: the segment
  $[x,y]_{f(\rho)}$ of centre $(x+y)/2$ and length $y-x+1$, whose beginning is
  $f(\rho)|\cdot|^x$ (`HalfSegment.toSegment_base`, with $x=(\mathrm{mid}-\mathrm{len}+1)/2$).
- `HalfMultisegment.toMultisegment f m` is the image of `m` under `HalfSegment.toSegment f`.

## Results

- `HalfSegment.toSegment_length`, `HalfSegment.toSegment_rank`,
  `HalfSegment.toSegment_base`.
- `HalfSegment.toSegment_translate`: `translate ρ a b j` goes to
  `centeredSegment (f ρ) a (halfSpan b - j)`, the segment
  $[-\alpha+\beta-j,\alpha+\beta-j]_{f(\rho)}$; its doubled midpoint $b-1-2j$ is twice
  $\beta-j$.
- `HalfSegment.toSegment_central`: `central ρ a` ($[-\alpha,\alpha]_\rho$) goes to
  `centeredSegment (f ρ) a 0`.
- `HalfSegment.kappaTwice_eq`: `kappaTwice b` $=2\kappa$, and
  `HalfSegment.kappa_le_iff_kappaTwice_le`: the bound $\kappa\le\beta-j$ of
  `HighlyNonTempered.kappa_le_halfSpan_sub_iff` is the bound
  $2\kappa\le b-1-2j$ of `HalfSegment.lt_half_iff_kappa_le`.
- `HalfMultisegment.toMultisegment_add`: the image of a sum is the sum of the images.
- `HalfMultisegment.toMultisegment_gl`: `gl ρ a b` goes to `glMultisegment (f ρ) a b`,
  the multisegment $m_{\rm GL}$.
- `HalfMultisegment.toMultisegment_doubled`: `doubled ρ a b` goes to
  `2 • upperHalf (f ρ) a b`, that is
  $2[-\alpha+\beta,\alpha+\beta]_{f(\rho)}+\dots+2[-\alpha+\kappa,\alpha+\kappa]_{f(\rho)}$.
- `HalfMultisegment.toMultisegment_hnt`: `hnt m₀ ρ a b` goes to
  `multisegment (f ρ) a b (toMultisegment f m₀)`, the multisegment
  $m=m_0+2[-\alpha+\beta,\alpha+\beta]_{f(\rho)}+\dots+2[-\alpha+\kappa,\alpha+\kappa]_{f(\rho)}$
  of Definition 6.4.1.

## Proofs

The segment statements unfold `toSegment`, `centeredSegment` and `halfSpan` and compare
the real twists by `ring` after pushing the integer casts. The multisegment statements
rewrite `Multiset.map` of a `Multiset.range` image with `Multiset.map_map` (and
`Multiset.map_nsmul` for the doubled part) and apply `toSegment_translate` termwise, so
the two encodings agree index by index.
