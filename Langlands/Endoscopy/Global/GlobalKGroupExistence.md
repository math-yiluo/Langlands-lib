# A global K-group through a quasi-split component

`Langlands.Endoscopy.Global.GlobalKGroupExistenceStatement` concerns a number
field \(F\) in universe zero and a connected reductive quasi-split group
scheme \(U/F\) whose derived group is simply connected. For every family
\(c_v\) of `ClosureMap F (AtPlace F v)`, it asks for a `GlobalKGroup F`
\(H\) and an index \(i\) such that

* the group scheme of component \(i\) **equals** \(U\), so a map into \(U\)
  can be used by rewriting this equality,
* the chosen simply connected cover of the derived group of **each** global
  component is an isomorphism, and
* at every place the localization uses precisely \(c_v\), including its
  embedding of closures and its restriction homomorphism.

The conclusion uses the full [component condition](../../Stabilization/Geometric/Frame.md)
both globally and locally. From each base component the indices enumerate
the image of the first cohomology of the simply connected cover in that of
the component. In particular all real-place classes in this image enter.
The [local product structure](../../Stabilization/Geometric/LocalProduct.md)
identifies global indices with tuples of local ones. On each tuple it
includes an isomorphism over the adele ring specializing to the given local
identifications and an injective map on adelic points with precisely the
restricted product as image.

For a finite place \(v\), assume `IsUnramifiedGroup v` for \(U_{F_v}\),
meaning quasi-split over \(F_v\) and split over the maximal unramified
extension. Let \(j\) be the image of \(i\) at \(v\) and \(G\) the group scheme of
this local component. The conclusion requires the same unramifiedness for
\(G\) and a reductive integral model \(M\) of \(G\) over the valuation ring of
\(F_v\) with
\[
 M(\mathcal O_v)=H.\mathrm{integral}(v,j)\subseteq G(F_v).
\]
Here the valuation is `FiniteCompletion.valuativeRel v`. This equality
fixes the subgroup used in the restricted product at **every** such place,
including any unramified places excluded by a particular arithmetic model.

## Origin and scope

James Arthur, *A stable trace formula I. General expansions*, §4, pp. 51–53
and 58 (`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
describes frames, the cohomological condition and the local product
structure, then asserts existence through a given connected reductive
group on p. 53. The auxiliary extension on p. 58 motivates the application
with simply connected derived group. This statement specializes existence
to quasi-split \(U\) with that property and adds explicit choices of
representatives, closure maps and levels. The level requirement comes from
the integral model condition in the unramified auxiliary data of
[Auxiliary](Auxiliary.md). It goes beyond the restricted product condition
alone, which is insensitive to changing finitely many levels. No central
extension, dual data or character is an input or conclusion here.
