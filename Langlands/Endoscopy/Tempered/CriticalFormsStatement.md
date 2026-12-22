# Components and tests of a realized critical family

`Langlands.Endoscopy.Tempered.CriticalFormsStatement` connects the determinant model of a standard parameter image to a simultaneous family $D$ on the critical range. It uses `CriticalComponentsStatement`, `ComponentSignsStatement`, `TorusEllipticStatement`, `MokSignsStatement`, the simultaneous inputs and a determinant presentation.

There is a homomorphism $\rho$ on raw signs and a bijection $\alpha$ from the given sign quotient to the components of the image, with $\alpha([t])=\rho(t)$ in multiplicative notation. Every admissible unitary labeling has a compatible component isomorphism. These choices precede the choice of global forms.

Take any `ComponentForms` with `Identities` and the two separate product formulas `D.PureTerms` on $i\mapsto\alpha(i)$ with a common test map. The resulting component terms are generic if the image is generic. Every isomorphism reading the indicated raw labels gives `MokProducts`. If in the regular case the scalar group is finite and the rotation torus is supplied, one also has `ArthurProducts` and a `Localization` on `criticalSet`. Its component map is the restriction of $\alpha$, and its test map is exactly the given one. The regular set is the elliptic subset. Both exceptional sets are the full component group, even when it has one element.

This is a derived compatibility result for `ComponentForms`, `CriticalReadoutStatement` and `PureLocalizationStatement`. The global forms and their product formulas are inputs. No identity of the two sums is required or asserted.

## Mathematical sources

The component terms and critical summation ranges follow Arthur, *The Endoscopic Classification of Representations*, (4.2.4)–(4.2.5), (4.5.16) and §6.4, pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, (5.1.12), (5.2.3)–(5.2.8), (5.7.23) and §7.4, pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
