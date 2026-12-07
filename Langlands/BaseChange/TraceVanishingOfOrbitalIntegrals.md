# Traces of test functions whose regular semisimple orbital integrals vanish

The module `Langlands.BaseChange.TraceVanishingOfOrbitalIntegrals` states and proves that the
character of an irreducible admissible representation of \(\mathrm{GL}_n(F)\), \(F\) a
nonarchimedean local field of characteristic zero, vanishes at every locally constant compactly
supported function whose orbital integrals vanish at every regular semisimple element. This is
the Weyl integration formula applied to Harish-Chandra's character function
(Harish-Chandra 1999, Theorem 16.3; Henniart–Lemaire 2011, II.2.10, formula (2)): the trace is
\(\int f\,\Theta_\rho\), and the Weyl integration formula writes this integral as a sum over
the conjugacy classes of maximal tori \(T\) of integrals over the regular points \(t\) of \(T\)
of \(\Theta_\rho(t)\) times the orbital integral of \(f\) at \(t\), weighted by the Weyl
discriminant.

## Statement

`TraceVanishingOfOrbitalIntegralsStatement.{u, uV}` quantifies over a nonarchimedean local
field `F : Type u` of characteristic zero (`[ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F] [CharZero F]`), `n : ℕ`, and a Haar measure `μ` on
`GeneralLinear n F` with its Borel σ-algebra and the topology of
`LocalFieldTopology` (Hausdorff, locally compact, totally disconnected). For every irreducible
admissible representation `ρ` of `GL_n(F)` on a complex vector space `V : Type uV` (with
admissibility proof `hρ`) and every `f : SchwartzBruhat (GeneralLinear n F)`: if for every
regular semisimple `γ` (`IsRegularSemisimple`), every right-invariant Haar measure `μγ` on the
centralizer `glCentralizer γ` and every measure `νγ` on the quotient
`LeftQuotient (glCentralizer γ)` compatible with `μ` and `μγ` (`IsCompatible`), the orbital
integral `orbitalIntegral γ νγ f` is `0`, then `Character.distribution μ ρ hρ f = 0`.

The hypothesis is the conjunction of `OrbitalIntegralsVanishOffElliptic μ f` (module
`Langlands.BaseChange.EllipticOrbitalIntegral`) with the vanishing at the regular elliptic
elements.

`traceVanishingOfOrbitalIntegrals` proves it.

## Proof

The proof follows the proof of `ellipticTraceDeterminationFromLocalIntegrability` (module
`Langlands.BaseChange.EllipticTraceDeterminationReduction`), with a single character and
without its elliptic step.

1. `characterLocalIntegrability` (module `Langlands.BaseChange.EllipticTraceDetermination`)
   gives a function \(\Theta\) that is locally integrable, represents the character
   distribution of \(\rho\) (so \(\mathrm{tr}\,\rho(f) = \int f\,\Theta\,d\mu\)) and is locally
   constant near every regular semisimple element. Its values are conjugation invariant on the
   regular semisimple set (`hasCharacterValue`, `unique`, `conjugate`).
2. The function \(g = f\,\Theta\) is integrable. The regular semisimple set is open and
   conull (`regularSemisimpleOpenConull`), so \(\int g\) is the integral over it.
   `ordinaryWeylIntegralDecomposition`, applied with a set of representatives of the tori
   (`WeylTorus.exists_isRepresentativeSet`), the measures of
   `WeylTorus.exists_ordinaryMeasures` and the discriminant weights, writes it as a sum over
   tori of integrals over their regular points.
3. At a regular point \(t\) of a torus, \(\Theta\) is constant on the conjugacy class of
   \(t\), so the inner integral is \(\Theta(t)\) times an orbital integral of \(f\) at \(t\)
   (`WeylTorus.exists_orbitalIntegral_eq`), which vanishes by hypothesis. Hence every term of
   the sum is \(0\).
