# The rational weight of a bounded central lift

Arthur, *A stable trace formula II. Global descent formulas*, §1,
(1.4)–(1.5), and §2, Corollary 2.2(a), use the ellipticity and
outside-level indicator on the quotient. `CentralOrigin` specifies a
rational point of the global centre, bounded outside \(S\), a component
where it gives a semisimple lift and the equality of the localized
quotient class with the given one. This condition is independent of
the chosen hyperspecial levels.

`CentralSection.neutralEquiv` identifies the neutral centralizer of a
central section with the ambient connected reductive group. Indeed
the identity represents the full centralizer, which is consequently
connected reductive. The neutral inclusion represents the very same
functor and is the underlying map of the identification. Thus central
cocharacters of the neutral centralizer remain central under inclusion,
which proves ellipticity.

`CentralOrigin.representative` uses the boundedness of the component
value in the local groups and then in the adelic point model. At finite
places outside \(S\) the chosen hyperspecial subgroup is maximal compact.
It contains every bounded central element by `mem_centralUnits_iff_bounded`.
There are no archimedean places outside \(S\), so the identity conjugator
works everywhere required. `weight_ne_zero` applies the weight comparison
for bounded representatives and independence of the chosen class
representative to the resulting point of the rational fibre.
