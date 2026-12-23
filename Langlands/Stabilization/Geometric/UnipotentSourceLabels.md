# Identifying the stable coefficient on each occurrence

In the reindexing of Arthur, *A stable trace formula I. General expansions*,
§10, pp. 139–140, an enlarged coefficient must be identified on both a Levi
product and each of the flags above it. `Enlargement.sourceLabel` computes
the admissible stable elliptic label from the summand in the recursion of
§7, (7.3)–(7.4). It assumes `StableSource`, as supplied in the one-place
argument by `GoodPlaceData.stableSource`.

* For a proper summand the coefficient comes from the actual lower family
  in `CoefficientCase.LowerFamilies`. Its `Uses` law identifies the elliptic
  sets and the coefficient, since the source pair is admissible.
* A distinguished summand belongs to the support of the residual
  coordinates. `Enlargement.admissibleParts` transports the dichotomy of
  the enlarged Hecke trace data to this case. If both inputs vanish on
  the part then its residual is zero, contradicting membership in the
  support. Thus the stable index is admissible. Its coefficient is the
  residual coordinate by definition.

`StableLevel.Sources.label` applies this construction to both the full
group and the proper Levis. `IdentityAuxiliaries.Sources.flagLabel` uses
the corresponding data on the auxiliary for a proper flag and the base
data for a distinguished flag. In `Sources.Aligned` each label in an orbit
is related to that of the chosen product representative by a change of
presentation as specified in `StableLeviAlignment`. Given these changes
and the coefficient recursion, `Aligned.coefficients` proves the two
coefficient equalities used by `IdentityAuxiliaries.Transport`. The
integral and test evaluation factors are separate.
