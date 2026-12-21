# Statements: rigid inner twists of `SL₂` over `p`-adic fields

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Corollary 3.8 and Corollary 5.4, together with the
author's errata `kaletha-errata-addenda-2024`. The errata state Corollary 5.4 for `H¹_ab`, which
equals `H¹` when `F` is `p`-adic. Definitions are in `Langlands.Endoscopy.Rigid.SL2`. This file
states the result and does not prove it.

`SL2RigidH1Statement`: let `F` be a `p`-adic field (a nonarchimedean local field of characteristic
`0`), `K` a separable closure, and `W` Kaletha's canonical extension, normalised by the Library's
local invariant `GaloisCohomology.Local.invariant`. Then

- `H¹(u → W, μ₂ → SL₂)` has exactly two elements;
- the class of a rigid cocycle `z` is non-trivial if and only if every non-zero matrix in
  `twistedFixed W z` has non-zero determinant, i.e. the `F`-form of `M₂` attached to `z` is a
  division algebra.

Mathematical origin. For `p`-adic `F` the pairing of Corollary 5.4 is perfect, so
`H¹(u → W, Z → G)` is the Pontryagin dual of `π₀(Z(Ĝ̄)⁺)`. For split `G` and `Z = Z(G_der)` this
group is `Z([Ĝ]_sc)` (the remark after Corollary 5.4). For `G = SL₂` that is `Z(SL₂(ℂ)) = μ₂`,
which gives two classes. By Corollary 3.8 (`p`-adic, `G` split) the map
`H¹(u → W, μ₂ → SL₂) → H¹(Γ, PGL₂)` is bijective. The non-trivial class of `H¹(Γ, PGL₂)` is that
of the quaternion division algebra over `F`, and the algebra attached to a cocycle is the twisted
form of `M₂` that the cocycle defines. The trivial class gives `M₂(F)`, which contains non-zero
nilpotent matrices. The non-trivial class gives the quaternion division algebra, in which every
non-zero element is invertible.

`Langlands.Endoscopy.Rigid.CorollaryStatement` and `Langlands.Endoscopy.Rigid.PairingStatement`
state the general results for connected reductive group schemes. This file gives the `SL₂` case
directly on `K`-points.
