# Inversion of finite rows from fibre integrals

This is a conditional step for the comparison of weighted characters in
Arthur, *A stable trace formula I*, §6, pp. 88–89, especially (6.6).
The level tests are motivated by §3, pp. 38–39.

Fix an inducing Levi \(M\), a level unitary class \(\pi\), and the local
inverse and compound branch data of `FibreInversion`. Write \(b_j\) for
the product of local inverse coefficients and \(\Delta_j\) for the
finitely supported ordinary coefficient row of branch \(j\).
`inversion_on_level` proves
\[
 \sum_j b_j\Delta_j=[\pi],\qquad
 \sum_j b_j I_j^{\mathrm{transferred}}(f)=I_M(\pi,f)
\]
for every ambient level test \(f\). The first equality is in the space
of finitely supported functions on the ordinary level classes. The right
side has value one at \(\pi\) and zero elsewhere. The character evaluations
in the second equality are those in the given branch and character data.

The theorem uses `LevelModel` on \(M\), product fibres with the prescribed
pushforward measure and the following matching condition
(`MatchesOnFibres`).

* For each outer index the trace density has a finite sum of products
  expansion on almost every fibre, with continuous local factors.
* For each middle index there are local tests whose chosen local traces
  equal the corresponding local moments almost everywhere. The same
  tests, evaluated on the local transferred rows, give the height
  expansions `InducingFibre.Expansion` in every branch with the original
  weights. This includes the domination and orbital tensor hypotheses.

`levi_reductive` realizes the Levi as a cocharacter centralizer using
semistandard dynamic coverage and the closed inclusion. Hence the level
model gives a realization of the mixed kernels. `integrated_of_moments`
computes the ordinary integral by `ProductFibres.trace_product` and
substitutes the local moment identities. This supplies `Integrated` on
all mixed generators. The ordinary interpolation argument in
`mixed_recover`, applied to the indicator of each class, proves the row
identity (`recovered_row`). A sum over a support missing the selected
class contributes zero. `mixed_endoscopic_eq` gives the second identity.
The existence of matching local tests and the compound branch limits
remain inputs.
