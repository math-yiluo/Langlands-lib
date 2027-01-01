# Norm characters on the central correction

The central cocycle of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§1.10–1.11, pp. 117–118 and §2.1, p. 122 affects the
choice of geometric origin. The root norms of *L'endoscopie tordue
n'est pas si tordue, intégrales orbitales*, May 2006 manuscript, §3.3,
pp. 27–28 are insensitive to this correction. The point here is that
one needs the ambient center to treat roots outside the original Levi.

For a split pinning over an algebraically closed field, a based root
cycle and a torus point whose image commutes with all group points,
`DiagramRootCycle.orbitCharacter_central` gives value one for the
character accumulated in any number of steps. The group is smooth
and separated, so commutation on points gives scheme-theoretic
centrality. It persists on constant points. Each root has value one
there, and the orbit character is a sum of roots.

Now work over a nonarchimedean local field of characteristic zero
with a twisted Levi model and an original pinning. `cycle` uses the
given based action on its absolute roots. For a quotient character
satisfying `NormCharacter`, `pull` identifies its pullback through the
quotient and the pinning chart with the orbit character over one
period. Pair both sides with all cocharacters and use perfection of
the split pairing. `NormCharacter.central` transports a geometric point
of the reference torus into the pinning torus. If its image in the
ambient group is central, the orbit calculation gives value one for
the norm on its image in the quotient.

For a `PinnedLevi.Correction` at a pinning field, `ambient_center`
identifies the image of its torus correction with the ambient pinning
correction using the compatibility at the origin. The coboundary
equation therefore reduces the claim to `correction_central` in
`DiagramPinnedOriginProof`. Finally `norm_cocycle` uses the original
orbit coordinates to apply the preceding result to each diagram norm
character and every Galois element. It imposes no connectedness
assumption on the center.
