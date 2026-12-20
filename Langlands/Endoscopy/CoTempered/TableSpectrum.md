# The Jacquet spectrum of the tempered occurrences of a packet table

Source context: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix C. The derivatives `D^{(k)}_{ρ|·|^x}` of Definition C.2.1 act on
the irreducible tempered representations of good parity of the groups in all ranks. Theorem
C.4.3 describes them through L-parameters and characters.

## Content

A `JacquetSpectrum` (module `Langlands.Endoscopy.CoTempered.JacquetSpectrum`) consists of the
following data:

- representations with parameters (multisets of blocks `(class, length)`) and generator values;
- an injective map `code` of the representations into a set `U` of ambient labels;
- Jacquet operators `jac ρ d` on `U →₀ ℕ`.

Its derivative system `system` extracts the derivative at the full multiplicity from powers of
`jac`. This module makes the representations those of a packet table
(`Langlands.Endoscopy.Classification.PacketTable`):

- `TableLabels B W`: for every key `x` of `B`, a map `label x : (B.P x).I → W × ℕ` that assigns
  a class and a length to each block of the parameter. For a tempered block `ρ ⊠ S_d` the
  intended value is the class of `ρ` and the length `d`. This module imposes no condition on
  the labels.
- `TableOcc B`: an occurrence `occ` of the packet at a key `key`, together with proofs that the
  parameter of the key is tempered and that all its blocks have good parity
  (`(B.P key).bad = 0`).
- `TableIrr B = Σ H : B.C.G, B.S.Irr H`: the irreducible classes of the groups of the table in
  all ranks.
- `TableOcc.param L z`: the multiset of the labels of the blocks of `z.key`.
- `TableOcc.gen L z c e`: the value `B.sign z.key z.occ (e j)` of the pairing at the generator
  of a block `j` with label `(c, e)`, and `1` if no block has that label. When several blocks
  share a label, a block is chosen among them. `TableOcc.gen_of_label` shows that the value
  equals the value at any block with that label, provided the pairing agrees on blocks with
  equal labels.
- `TableOcc.code z`: the group of the key together with the irreducible class
  `(B.packet z.key).label z.occ`.
- `TableOcc.mem_param`: `(c, e)` is a block of `param L z` exactly when some block of `z.key`
  carries that label.
- `tableSpectrum B L hcode jac : JacquetSpectrum W`: the spectrum with these representations,
  parameters, generator values and ambient labels. Here `hcode` proves that `TableOcc.code`
  is injective, and `jac` is the supplied family of operators.

## Scope

The definitions record data only. This module states no relation between `jac` and actual
Jacquet modules of the representations `B.Y.group H`, and it proves no injectivity of `code`.
Injectivity amounts to disjointness of tempered packets and multiplicity freeness, and it enters
as the hypothesis `hcode`.
