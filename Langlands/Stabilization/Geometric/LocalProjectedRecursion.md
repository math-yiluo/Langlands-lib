# Support from compact recursions on the source

In James Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 32–33 and 36–38, the compact modifications give support control
for constructing the compact variants of the cuspidal functions. The
regular values for a source test with central character use a compact
input cut out at the ambient height of the Levi argument. The height
therefore depends on the point at which the value is evaluated.

`SourceCentre.Inclusion.CompactRow` presents such a function `c` of the
test and the regular Levi point. Its `row` is a family of distributions
on compact orbital classes. It translates under central shifts of the
common regular domain and has bounded support modulo the centre for each
fixed compact input. The field `computes` identifies the value of `c`
with the value of this row on `inputAt`. The following constructions give
the fields from compact recursions and transfer data.

* `CompactRow.ordinary` uses the weighted support and triangular recursion
  in `CompactRows` and a `CompactRows.Translation` for each shift. The
  comparison map `q` from the source classes to the indicated group of
  the system intertwines the two pullbacks. Uniqueness of the triangular
  recursion gives translation of the resulting compact row.
* `CompactRow.principal` also uses stable subtraction. Compatibility of
  the lower transfers after stable projection and descent of the lower
  terms give the translation law by induction. As this row is evaluated
  on ordinary classes, this step needs no descent at the top.
* `CompactRow.endoscopic` uses an endoscopic integral computed on Levi
  transfer presentations. The individual support bounds pass to the
  source by the compact matching hypothesis and finite union. A
  presentation of each shifted argument with the required individual
  translation identities gives translation of the sum.

When the map of central subgroups is surjective, `CompactRow.bounded`
applies `Inclusion.restricted_support` to obtain a compact bound modulo
the centre for the varying input. For the ordinary comparison the two
rows are the modified ordinary and endoscopic integrals. For the
principal stable construction the row is the modified stable integral.
The identifications of these integrals with the projected values are
explicit hypotheses of the constructors.
