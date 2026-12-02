# Picard classes defined by node units

`Pinching.pic` is the Picard class of `Pinching.K` for a labeling by
global units on \(T\), given the equalizer and the local unit condition.
It computes the classes with trivial component pullbacks through the
following operations on the twisted modules.

- `pic_mul` multiplies the branch ratios by multiplying component
  functions. On a common open for two local frames, their
  componentwise product is a frame for the product ratio. On overlaps
  it transforms by the product of the two transition units, giving the
  tensor product isomorphism by gluing.
- `pic_component` uses the adjoint of projection to the given
  component. The map on the component pullback of the twisted module
  takes each pulled-back local generator to an invertible section of
  the structure sheaf. It is therefore an isomorphism.
- `pic_coboundary` uses a family of units \(a_i\) on \(T\) when the
  components have maps to \(T\) split by the branches. Their component
  pullbacks form a global free generator for the ratios of \(a_i\)
  at the two branch indices. Conversely,
  `exists_coboundary_of_pic_eq_one` evaluates a global frame of a
  trivial twisted module to obtain units on the components. If all
  component units pull back from \(T\), the twisting units are the
  corresponding ratios of units on \(T\).
- `exists_pic_of_component_eq_one` chooses trivializations of the
  component pullbacks of the given line bundle. A local frame gives
  one unit-valued function on each component via these trivializations.
  At each node the ratio of branch values is unchanged when the frame
  is rescaled, as the same scalar restricts along both branches. The
  ratios glue on \(T\) and are units by the local unit criterion.
  The families of functions of the local frames then give frames for
  the resulting twisted module. They have the same transition
  functions as the original frames, yielding an isomorphism.

This construction implements the exactness at the branch units and
at the Picard group in the normalization calculation of Bosch,
Lütkebohmert and Raynaud, *Néron Models*, §9.2, Example 8, using
explicit locally free sheaves.
[Proof of the kernel statement](../NodalPicardKernelProof.md)
