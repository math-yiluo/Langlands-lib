# Extension of smooth presentations of bundle stacks

`Langlands.Ngo.Hitchin.extensionPresentation` applies
`extensionPresentationReduction` to the isomorphism scheme theorem,
spreading of bundles, and infinitesimal lifting of reductions. It keeps
the parameter scheme `U` of the given presentation. The equivariant map
from the `J`-bundle `P` to the `K`-bundle `Q` identifies the latter as
the extension of structure group.

The reduction uses spreading on affine opens of `U` to deduce that `U`
is locally of finite type over the field. For a test `K`-bundle over `T`,
the isomorphism scheme on `U × T` then represents the chart fibre and
is locally of finite presentation over `T`. The hypothesis on reductions
over algebraically closed fields and surjectivity of the original
presentation make the fibre surjective over `T`.

For smoothness, a point of this fibre over a square-zero quotient gives
a reduction of the restricted test bundle. Lift that reduction, then
lift the chart point for `P` by the original smooth presentation. The
comparison of equivariant maps in `BunAlong.lifts` shows that the induced
isomorphism for `Q` restricts to the prescribed one. This gives the
affine square-zero lifting criterion on the representing scheme.
