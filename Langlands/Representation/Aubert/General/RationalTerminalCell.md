# An open-cell map to the terminal quotient

Fix the standard rational family, a retained subset $K$ of the simple labels
and a standard cocharacter for $K$. Write $p,q$ for normalized standard
and opposite Jacquet restriction to the literal Levi and $i,j$ for the
respective inductions. Put $d=r-|K|$ with $r$ the number of simple labels.
Here $F$ denotes `FaceStage.terminal` in degree $d$ for `rationalFaceFamily`.
Composition in the formulas below is right to left.

* `retainedIntoTerminal` is the natural map $ip\to F$. It uses
  `FaceStage.intoTerminal` from `General.FaceTerminal` at the complement
  of $K$, identifying the double complement with $K$.
* `opposedIntoTerminal` gives $\beta:jq\to F$. For a lift $n$ of
  `longestRep` at $K$, conjugation by $n^{-1}$ carries the opposite
  parabolic, its Levi and radical to the standard groups at
  `associatedSubset` of $K$. This is the membership test in
  `associatedOpposite_mem_of_pointRootSigns`. Apply
  `inductionJacquetConjugationIso` from `General.ConjugateTerms` with
  $g=n^{-1}$ and then the retained map at that associated subset.
  Thus the section is evaluated at $ny$ and its value translated by
  $n^{-1}$ on coinvariants, as in `inductionJacquetConjugationIso_hom_eval`.
* `rationalTerminalCell` is the natural transformation
  $\tau_X=p(\beta_X)\circ u_{qX}:qX\to pFX$, where $u$ is
  `rationalOppositeCellUnit` in `General.RationalOppositeCellUnit`.

For $f:ipFX\to X$, `IsTerminalCellMate` of weight $w$ means

$$
q(f)\circ v_{pFX}\circ\tau_X=w\,1_{qX},
$$

where $v$ is `Connected.rationalStandardCellUnit` from
`Connected.StandardCell`. This is an internal way of recording the
normalization. When $v$ is the unit of $i\dashv q$ and $\tau_X$ is
invertible, the equation specifies the arrow with mate $w\tau_X^{-1}$.
The definitions are on all smooth objects in the indicated universe.
They require neither that adjunction nor invertibility of the cell map.
