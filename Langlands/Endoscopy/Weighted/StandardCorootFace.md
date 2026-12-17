# Choosing a common Levi face

Let $M$ be a pair of corresponding Levi subsystems for a nonstandard
isogeny with a common action of a finite group. `StandardCorootFaceStatement`
gives two criteria for the base on the first side to be adapted to the
first Levi.

* `StandardLeviCoroots A M.first` means that a coroot of $A$ belongs
  to the Levi exactly when it belongs to the rational span of the simple
  coroots in the Levi.
* `LeviCorootFace A M.first` means that a rational linear form on the
  first cocharacter space is nonnegative on simple coroots and vanishes
  exactly on the Levi coroots among all coroots.

The first assertion is their equivalence. The second uses a bijection
of the two root index sets carrying the first simple set onto the second.
If $\psi_*$ takes each first simple coroot to a **positive** rational
multiple of its corresponding simple coroot, the span criterion is
equivalent to `StandardCorootPair M`, which specifies a common positive
chamber and a common Levi face.

These are linear criteria for the compatible simple systems used in
Waldspurger, §6.3 pp. 170–171. A simple system is linearly independent,
so one can prescribe zero on the Levi simple coroots and one on the
others. Every coroot has simple coordinates of a single sign. Thus
vanishing detects support in the chosen subset. For passage to the other
side, `M.coroots` identifies the sets of Levi coroot lines, and the
Levi condition is unchanged under negation. Positive scales preserve
the required signs when transporting the forms.

Source `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§6.3 p. 170, the Borel pairs and simple coroot systems after (20),
and p. 171, the decomposition by simple orbits and their scales.
