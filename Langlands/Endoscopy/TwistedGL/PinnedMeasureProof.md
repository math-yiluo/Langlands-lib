# Proof of the pinned transport of the inversion measure

The module `Langlands.Endoscopy.TwistedGL.PinnedMeasureProof` proves
`PinnedMeasureStatement` as the theorem `pinnedMeasure`. The statement is the change
of variables used for the left rectangle in AGIKMS, Theorem 3.4.2, pp. 71–72, together
with Lemma 3.2.1, p. 66 (transport of the signed Weyl representative), with the measure
normalization of §1.2. The proof below is the one carried out in Lean. All auxiliary
results are private to the module.

Throughout, \(\theta\) is the pinned twist `glTwist c n hc`, the conjugate inverse
transpose by the signed antidiagonal matrix. Write \(\bar\imath = n-1-i\) (`Fin.rev`).
All computations use the entry formula `glTwist_entry`:
\(\theta(g)_{ij} = (-1)^{i}(-1)^{j}\,c\big((g^{-1})_{\bar\jmath\,\bar\imath}\big)\).
The permutation `thetaWeyl w` is the conjugate \(w_0 w w_0\) of \(w\) by the longest
element \(w_0 : j \mapsto \bar\jmath\).

## 1. Block combinatorics

- `thetaWeyl` is multiplicative and commutes with inversion (`thetaWeyl_mul`,
  `thetaWeyl_inv`).
- `titsExponent_rev`: \(e_{w_0 w w_0}(\bar\jmath) + w(j) = e_w(j) + j\), where
  `titsExponent` \(e_w(j)\) is the number of \(k > j\) with \(w(k) < w(j)\). Indeed
  \(e_{w_0ww_0}(\bar\jmath)\) is the number of \(k < j\) with \(w(k) > w(j)\), and each
  side counts the \(k\) with \(k < j\) or \(w(k) < w(j)\) once, split into two disjoint
  sets.
- `permute_reverse`: reversing a reordered shape gives the reversed shape reordered by
  the conjugated block permutation.
- `thetaWeyl_blockPermutation`: conjugation by \(w_0\) carries the coordinate
  permutation `B.blockPermutation e` to `B.reverse.blockPermutation (thetaWeyl e)`. The
  proof computes both sides on a coordinate \(y\) of block \(k\) at offset \(a\) with
  the block offsets `runOffset`. The offsets of block \(i\) in \(B\) and of block
  \(\bar i\) in the reversed shape add up to \(n\) minus the block size
  (`reverse_runOffset_add`).

## 2. Tits lifts and the target radicals

- `titsLift_entry` gives the entries of the Tits lift: the \((i,j)\) entry of
  `titsLift F w` is \((-1)^{e_w(j)}\) if \(w(j) = i\) and \(0\) otherwise. The Tits
  lift, a permutation matrix times a diagonal matrix of signs, equals its own inverse
  transpose (`inverseTranspose_titsLift`).
- `glTwist_titsLift`: \(\theta(\mathrm{titsLift}\,w) = \mathrm{titsLift}(w_0 w w_0)\).
  By the entry formula, the entry at \((\bar\imath,\bar\jmath)\) of the left side is
  \((-1)^{\bar\imath}(-1)^{\bar\jmath}\,c\big((-1)^{e_w(j)}\big)\) when \(w(j) = i\) and
  \(0\) otherwise; \(c\) fixes \(\pm1\). The identity `titsExponent_rev` turns this sign
  into the Tits sign \((-1)^{e_{w_0ww_0}(\bar\jmath)}\) of the conjugated permutation.
- With `thetaWeyl_blockPermutation` this gives
  `glTwist_weylRepresentative`: \(\theta\) maps the Weyl representative of
  \((B,\sigma)\) to that of \((B^{\mathrm{rev}}, \tau)\), where
  \(\tau = \) `thetaWeyl σ`.
- `glTwist_mem_parabolic`: \(\theta\) maps the standard parabolic of a shape \(C\) into
  the standard parabolic of the reversed shape. By the entry formula, a block of
  \(\theta(g)\) below the diagonal is read from a block of \(g^{-1}\) below the diagonal,
  which vanishes. `glTwist_map_unipotentSubgroup`: the diagonal blocks of
  \(\theta(g)\) are identity blocks when those of \(g^{-1}\) are, so \(\theta\) maps the
  unipotent radical \(U_C\) into \(U_{C^{\mathrm{rev}}}\). It maps \(U_C\) onto
  \(U_{C^{\mathrm{rev}}}\) because \(\theta\) is an involution and reversal of shapes is
  an involution (`map_reverse`).
- `glTwist_map_targetRadical`: \(\theta\) commutes with the conjugations defining
  `targetRadical`, because it carries one Weyl representative to the other.
  `permutedShape_reverse` identifies the reversed permuted shape, so \(\theta\) maps
  \(U' = \) `targetRadical F B σ` onto \(V' = \) `targetRadical F B.reverse τ`. This is
  the first conjunct of the statement.

## 3. The quotient homeomorphism

`radicalHomeomorph` is \(\theta\) restricted to \(U' \to V'\). It is a homeomorphism
because \(\theta\) is a continuous involution (`continuous_glTwist`). `quotientHomeomorph`
is the induced homeomorphism `Homeomorph.Quotient.congr` of the integration quotients
\((U \cap U')\backslash U' \to (V\cap V')\backslash V'\). It is well defined because
\(x_2 x_1^{-1} \in U\) if and only if \(\theta(x_2)\theta(x_1)^{-1} \in V\), by
`glTwist_map_unipotentSubgroup`. The formula \([x] \mapsto [\theta(x)]\) on arbitrary
representatives holds by construction. This gives the second part of the statement.

## 4. The measures

The library writes the inversion measure as the image of a product measure
(`Unnormalized.inversionMeasure_eq_map`). The measure
`inversionMeasure F.canonicalTopologicalData B μ σ` is the image under the chart
`Unnormalized.inversionQuotientChart F B σ`,
\(m \mapsto [\dot w^{-1} m \dot w]\), of the measure
\(\mu_{N_w} = (\text{inversion coordinates})^{-1}_* \prod_r \mu\) on the inversion
subgroup \(N_w\), where \(w = \) `B.blockPermutation σ⁻¹`. Here
\(\dot w\) is the Weyl representative and the coordinates are the entries at the
inversion roots `InversionRoot w`. By `thetaWeyl_weyl`, \(w_0 w w_0\) is the matching
permutation `B.reverse.blockPermutation τ⁻¹` for the new data.

The transport is reduced to the inversion subgroups as follows.

- `glTwist_mem_inversionUnipotent`: \(\theta\) maps \(N_w\) into \(N_{w_0 w w_0}\).
  The root \((i,j)\) of \(N_{w_0ww_0}\) corresponds to the root \((\bar\jmath,\bar\imath)\)
  of \(N_w\) (`isInversionRoot_thetaWeyl`, `rootReversal`). The restriction is
  `twistInversion`.
- `quotientHomeomorph_chart`: the quotient homeomorphism composed with the chart of
  \((B,\sigma)\) is the chart of \((B^{\mathrm{rev}},\tau)\) composed with
  `twistInversion`. This holds because \(\theta\) maps \(\dot w\) to the new Weyl
  representative.
- `map_twistInversion`: `twistInversion` carries \(\mu_{N_w}\) to
  \(\mu_{N_{w_0ww_0}}\). The proof writes `twistInversion` as \(m \mapsto \theta(m^{-1})\)
  composed with inversion \(m \mapsto m^{-1}\).
  - Inversion preserves \(\mu_{N_w}\) (`map_inv_coordinates`). The measure
    \(\mu_{N_w}\) is a Haar measure on \(N_w\) (`isHaarMeasure_coordinates`, from the
    library's left-translation invariance `inversionCoordinates_mul_measurePreserving`).
    It is also right invariant (`isMulRightInvariant_map_inversionCoordinates_symm`).
    Its image under inversion is therefore left invariant.
  - `map_involution_eq_self` turns this into equality. In a locally compact, second
    countable group, a continuous involution \(h\) that carries a Haar measure \(\mu\)
    to a left-invariant measure fixes \(\mu\). By uniqueness of Haar measure
    \(h_*\mu = c\,\mu\), applying \(h\) twice gives \(c^2 = 1\), and \(c = 1\) because
    \(c \ge 0\). The group \(N_w\) is locally compact and second countable because the
    inversion coordinates are a homeomorphism onto a finite product of copies of \(F\).
  - In coordinates, \(m \mapsto \theta(m^{-1})\) sends \(X\) to
    \(r \mapsto (-1)^{i}(-1)^{j}\,c(X_{\bar\jmath,\bar\imath})\) for the root
    \(r = (i,j)\) (`twistInversion_inv_coordinates`): by the entry formula with
    \(g = m^{-1}\), the \((i,j)\) entry of \(\theta(m^{-1})\) is
    \((-1)^{i}(-1)^{j}\,c(m_{\bar\jmath\,\bar\imath})\). So this map is a relabelling of the coordinates by `rootReversal` followed by
    coordinatewise maps \(x \mapsto s\,c(x)\) with \(s = \pm1\).
  - Each map \(x \mapsto s\,c(x)\) preserves every additive Haar measure \(\mu\) on the
    field (`measurePreserving_signTwist`). It is a continuous additive involution, so
    the additive form `addMap_involution_eq_self` of the lemma above applies.
  - The product measure is therefore preserved (`measurePreserving_pi`,
    `measurePreserving_arrowCongr'`).

The main theorem `pinnedMeasure` chains these steps:
\(e_*\,\mathrm{chart}_*\,\mu_{N_w} = (e\circ\mathrm{chart})_*\,\mu_{N_w} =
\mathrm{chart}'_*\,\mathrm{twistInversion}_*\,\mu_{N_w} =
\mathrm{chart}'_*\,\mu_{N_{w_0ww_0}}\). Measurability of \(e\) holds because it is
continuous. All quotient and subgroup measurable structures are Borel, as in the
statement.

The proof uses no hypothesis on \(\mu\) beyond being an additive Haar measure. In
particular, it does not use self-duality.
