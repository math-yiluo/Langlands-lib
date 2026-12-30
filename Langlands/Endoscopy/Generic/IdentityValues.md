# Identity relative values and ordinary kernels

`Langlands.Endoscopy.Generic.IdentityValuesStatement` supplies the identity
case of ordinary transfer for the stable kernel calculation in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*, Appendix D.3,
pp. 184–185. It derives this case from the ordinary kernel comparison with
its actual diagram conditions.

Work over a nonarchimedean local field of characteristic zero with an
algebraic closure. Use an `OrdinaryContext` on three copies of the same
group, with equal pinnings on the endoscopic and quasi-split sides, the
identity cocharacter identification and twist, and trivial endoscopic
element and lifting cochain. Then the relative value for any two diagrams
exists and is exactly $1$. Consequently `unitDiagramData` satisfies
`OrdinaryGeometry`. For every kernel compatible with this context on
all three sides, `LieGlobal.OrdinaryKernels` implies `OrdinaryComparison`
for `identityLieData`, whose incidence relation is stable conjugacy.
The construction takes the context and the kernel compatibility as inputs.
