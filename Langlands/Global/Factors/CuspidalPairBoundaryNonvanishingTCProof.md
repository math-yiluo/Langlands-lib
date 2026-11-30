# Boundary nonvanishing of partial cuspidal pair products over totally complex fields

`cuspidalPairBoundaryNonvanishingTC` proves
`CuspidalPairBoundaryNonvanishingTCStatement`. At a totally complex
field, `cuspidalPairPoleAt_of_TC` specializes the completed pole
theorem `cuspidalPairPoleTC`. Absolute convergence and
`exists_partialPairL` give meromorphic partial continuation
for split-centre-trivial pairs.

For these normalized pairs the partial function on the right
half-plane is the exponential of the absolutely convergent
logarithmic Euler series. On a horizontal ray approaching
\(1+i\theta\), the exponential identity rules out an identically
zero meromorphic germ. The continuous logarithm divided by
\(\log(1/(\sigma-1))\) tends to the negative of the integer order
of the germ. `landauAsymptoticsReduction` gives this limit as
one for a contragredient pair at zero shift and zero otherwise.
The corresponding meromorphic orders are \(-1\) and zero.

`cuspidalPairBoundaryNonvanishingAt_of_continuation` applies this
argument at one number field. For an original unitary pair, choose
spectral presentations with irreducible admissible local components
in the field universe. The norm-power twists with exponents
\(-a,-b\) make both split central actions trivial. Unitarity
makes \(a,b\) purely imaginary. The enlarged omitted set contains
the exceptional sets of the two twisted presentations. At every
retained place the original and auxiliary spectra agree before
twisting. The twists scale the two spectra by \(q_v^a,q_v^b\),
so the shift \(s\mapsto s+a+b\) restores the original Euler factor
and preserves the boundary line. The finite-place comparison then
restores the omitted factors and transfers nonpositive order to
every meromorphic representative of the requested partial product.
The final presentation universe remains independent.

The completed pole profile and split-centre normalization are
Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
Theorem 11.7.1, printed p. 309 (PDF p. 320). The form of the
logarithmic limit at ordinate zero is Jacquet–Shalika II
(`jacquet-shalika-1981-euler-ii`, SHA-256
`4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`),
Theorem 4.1, printed pp. 805–806 (PDF pp. 30–31).
The implemented Landau limits use horizontal rays at every
ordinate and the four-factor positivity argument of Sarnak
(`sarnak-nonvanishing-line-one`, SHA-256
`f1e1acb1af252fdf5c4dbad1e6bd2eeb7cbefb6eeff10f66dd5cb9ed4402d77d`),
§1, (5), PDF p. 3. The boundary property is Shahidi
(`shahidi-1981-certain-l`, SHA-256
`66e7148a9c31eaf9318e7936141ae6083587fbf15e3e239af244826572483ea4`),
Theorem 5.2, printed p. 353 (PDF p. 58), which Shahidi states over
every number field; this file proves it over totally complex fields.
