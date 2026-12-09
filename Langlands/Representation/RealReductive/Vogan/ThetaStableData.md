# The θ-stable data of a Vogan character

The compact projection on the complex Cartan is `(1 + θ)/2`. The complex-linear extension of θ preserves the Cartan because the real Cartan is θ-stable. Composing λ̄ with this projection extends its compact restriction by zero on the split part.

`VoganThetaParabolic.HasRootGeometry` requires real evaluations of this projected weight on the coroots. The Levi Lie algebra in the ambient complex Lie algebra is the Cartan together with the root spaces of evaluation zero. The nilradical is the sum of the root spaces of positive evaluation. The roots are finite, and `rhoParabolic` takes the half-sum of the nilradical roots. The compact restriction of this half-sum is the shift ρ(𝔲|𝔱).

`VoganCharacterData.HasThetaStableData` takes a minimal parabolic pair in the real Levi. The Cartan Lie algebra is contained in the Levi, and its split part agrees with the pair's split part inside the real matrix algebra. Maximality among abelian subspaces of the real −1 eigenspace and the abelian zero-Levi Lie algebra express the maximally split Cartan in the quasi-split Levi. The image of the zero Levi under the subgroup inclusion is the compact Cartan factor `T`.

The inducing character δ is continuous. Its differential vanishes on the intersection of the compact Cartan Lie algebra with the derived Lie algebra of the real Levi, expressing fineness. Its value on the compact factor is transported by the actual subgroup inclusion. `HasCompactCharacter` specifies that Γ restricted to `T` is δ times the determinant of the restricted adjoint action on 𝔲 ∩ 𝔭, and that the differential of δ on the compact Cartan is the restriction of λ̄ minus the half-sum of the nilradical roots. `HasSplitExponent` identifies the differential exponent with the restriction of λ̄ to the split part and its exponential with Γ on `A`. The real part of this exponent is nonpositive on the trace duals of the positive restricted roots of the minimal parabolic.

## Source

David A. Vogan, Jr., *Representations of Real Reductive Lie Groups*, Birkhäuser, 1981. Proposition 6.6.2 and its proof, printed pp. 410–412, specify the association and its root geometry. Definitions 6.5.1–6.5.2, printed pp. 392–393, give the shifted weight and choice of the minimal parabolic. Definition 4.2.1, printed pp. 149–150, gives the negative-chamber condition. Definition 4.3.5 and Definition 4.3.8, printed pp. 172–173, give the quasi-split condition and fine-character criterion.

The Library source is `vogan-1981-representations-real-reductive` at SHA-256 `32dd344b307e26f05e45707df8470a223e9791da4ce1c76f0c26f829c447f55f`.
