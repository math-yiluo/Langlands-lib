# Proper Levi data for the invariant recursion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, pp. 197–198, subtract the proper Levi terms
$I_M^Y(\gamma,\omega,\phi_Y(f))$ from $J_M^G(\gamma,\omega,f)$.
The Levi maps are defined by weighted characters. See Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2, §6.4,
pp. 132–137, in particular the proposition on p. 134.

`LeviSpectrum.Realized` asks for a unique map representing the
spectrum on almost compact inputs. `restriction` puts this map
in the coordinates of `Expansions.LeviSpectrum` with the same
index type, height basis, weighted spectrum and probability Haar
measure. The Levi lattice origin is zero. The map to the ambient
height includes the shift of the origin under the twisted embedding.
The class coefficient uses the inverse phase at the chosen lattice
point on the imaginary torus.

`ProperRows` indexes the intermediate twisted Levis with proper
upper inclusion, once per image. It supplies their spectra with
`LeviSpectrum.Conditions` and their lower invariant forms on almost
compact classes. Each lower form depends on finitely many height
components for each geometric argument.

`phi` uses `compactPhi` of the restriction coordinates. `difference`
subtracts the pullbacks of the lower forms along these maps from
the specified compact term. `Descends` requires vanishing of the
difference on the compact orbital kernel. With this proof, `inputs`
gives `InvariantInputs` for the original source Levi. In
`MeasuredRecursionLaws` the compact term is `PointMeasures.weighted`
for the chosen row of the measured point family.
