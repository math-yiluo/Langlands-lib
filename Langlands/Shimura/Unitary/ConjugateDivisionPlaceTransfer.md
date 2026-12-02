# Clozel's involution at two conjugate division places

`ConjugateDivisionPlaceTransferStatement` concerns the two completed division
algebras at `p` and its conjugate `q`. It takes local Jacquet–Langlands
transfers at both places and an equivalence of the two split representations
after coefficient transport on one side and inverse transpose on the other.
It concludes that pulling back the division constituent at `p` along
`divisionLocalInvolution D p` gives a representation equivalent to the
division constituent at `q`.

`nonempty_equiv_comp_divisionLocalInvolution_of_divisionTransfer` proves the
statement on the actual local point groups. The two division charts in the
transfer hypotheses identify these groups continuously with division units.
The scalar-extended semilinear involution gives a ring equivalence to the
opposite algebra after changing the coefficients from `E_q` to `E_p`.
In the charts the division group map is that anti-isomorphism composed
with inversion. On the split side the group map applies inverse transpose
and the same coefficient change. Composing the given split
equivalence with inverse transpose cancels the second inverse transpose.

`Corresponds.inverseTranspose_inverseAntiUnits` gives matching after
the two group maps. `nonempty_equiv_division_comp_of_matches` then
identifies the pulled-back division representation by its trace on the
regular units. This gives the desired intertwiner in the original place
point groups.

The local comparison uses the involution of Clozel (1991), §3.1,
Corollary 3.4, and the division-place matching of Theorem 3.3(i).
Clozel's proof of Corollary 3.4 makes its local comparison at split
places. The calculation here uses the local Jacquet–Langlands character
identity at the division places.

- `clozel-1991-selfdual-galois`,
  SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`,
  §3.1, Theorem 3.3(i) and Corollary 3.4, printed p. 108.
  [Clozel (1991)](https://www.numdam.org/item/PMIHES_1991__73__97_0/)
- `badulescu-2008-global-jl`,
  SHA-256 `bbfe20d3ae2c8f119898236a90bb6c9563b1662965844b153e2a71e72bb52b9d`,
  §2.3, file `0704.2920.tex`, lines 485–503.
  [Badulescu (2008)](https://arxiv.org/abs/0704.2920)
