# The map ε_M̃ is a Schwartz function with rational spectrum

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.4, end of the proof of the proposition, pp. 977–978 (source
`moeglin-waldspurger-2016-twisted-stabilization-2`). For
\(f\in I(\tilde G(F),\omega)_{00}\otimes\mathrm{Mes}(G(F))\) the proof constructs
\(\epsilon_{\tilde M}(f)\in I_{ac}(\tilde M(F),\omega)\otimes\mathrm{Mes}(M(F))\) with
\[
I^{\tilde M}(\gamma,\epsilon_{\tilde M}(f))=
I^{\tilde G,\mathcal E}_{\tilde M}(\gamma,f)-I^{\tilde G}_{\tilde M}(\gamma,f),
\]
and shows that \(\epsilon_{\tilde M}(f)\) is the sum of
\(c\theta^{\tilde G,\mathcal E}_{\tilde M}(f)-c\theta^{\tilde G}_{\tilde M}(f)\) and a
function with compact support. From VIII.1.8 and VIII.3.6 the authors deduce:

* (6) the function \(\epsilon_{\tilde M}(f)\) is Schwartz;
* (7) for \(\tilde\pi\in D_{\mathrm{temp}}(\tilde M(F),\omega)\otimes\mathrm{Mes}(M(F))^*\),
  the function \(\tilde\lambda\mapsto I^{\tilde M}(\tilde\pi,\tilde\lambda,\epsilon_{\tilde M}(f))\)
  on \(i\tilde{\mathcal A}^*_{\tilde M}/i\tilde{\mathcal A}^\vee_{\tilde M,F}\) extends to a
  rational function on \(\tilde{\mathcal A}^*_{\tilde M,\mathbb C}/i\tilde{\mathcal A}^\vee_{\tilde M,F}\)
  whose poles have the form described in VIII.1.8(2).

The module `EpsilonSpectrum` states this deduction for a single almost compact class.
This module applies it to the maps of the module `EpsilonMap`. Those are
`Epsilon.epsilon` and every map satisfying `Epsilon.Realizes`. It also transfers the
two properties from the class to a function, in the form in which VIII.1.7 defines
Schwartz functions.

## Notation

Let `O : OrbitalChart D j` be an orbital chart with heights in a lattice `Λ` of a real
vector space, as in `EndoscopicSpectrum`. `leviChart O` is the `LeviChart` with group
`M`, height group `Λ`, height chart `D`, index type `j` and orbital chart `O`. The maps
of `EpsilonMap` are defined on a `LeviChart`; on `leviChart O` their values are
almost compact classes in `O.almost.Q`.

For a family `π` of linear forms on compact classes, `EndoscopicSpectrum.HasSpectrum O
coroot π q` consists of (6) and (7) for the class `q`, as explained in
`EpsilonSpectrum`. The set `pullback O π` consists of the distributions `T ∘ q₀` on
compactly supported tests, for `T ∈ π` and `q₀ = O.compact.kernel.mkQ` the map to
compact classes. When `T` is a twisted character, `T ∘ q₀` is the same character as a
distribution on the group.

`IsSchwartzRepresentative coroot O π S value φ` says four things of an almost compact
test `φ : D.ac`:

* it is bi-invariant under some compact open subgroup;
* its orbital integral `O.almost.orbital i φ` equals `value i` for every `i ∈ S`;
* it is Schwartz for `pullback O π` (`Schwartz.IsSchwartz`), so its height
  coefficients `T(1_X φ)`, the coefficients \(I(\tilde\pi,X,\varphi)\) of VIII.1.7(1),
  decrease rapidly;
* for every `T ∈ π`, its spectral function `Schwartz.spectralFunction D (T ∘ q₀) φ`,
  the Fourier series (4) of VIII.1.7, is the restriction to the imaginary torus of a
  coroot-rational function (`Schwartz.IsCorootRational`).

## The statements

`RealizedStatement` concerns a lattice with `FullLattice Λ` and a map `ε` that
satisfies `Epsilon.Realizes` on `leviChart O`. The defect is `IE − I` and the
comparison map is `θ`. Its fourth clause writes `ε f = θ f + O.ofCompact (c f)` with
`c` linear; this is the decomposition of the source. The statement asserts three
things:

* if `θ f` satisfies `HasSpectrum` for `π`, then `ε f` satisfies it for `π` and for
  `Submodule.span ℂ π`;
* if `θ = θE − θO` and both `θE f` and `θO f` satisfy `HasSpectrum` for `π`, the same
  conclusion holds. Here `θE` and `θO` stand for \(c\theta^{\tilde G,\mathcal E}_{\tilde M}\)
  and \(c\theta^{\tilde G}_{\tilde M}\);
* if `ε f` satisfies `HasSpectrum` for `π`, then some `φ : D.ac` with class `ε f`
  satisfies `IsSchwartzRepresentative`, with `S` the regular index set of
  `Epsilon.Realizes` and values `IE(f) − I(f)`. That is, the orbital integrals of `φ`
  at the regular indices are the defect at `f`.

`ConstructedStatement` concerns the map `Epsilon.epsilon` built on `leviChart O`. It
assumes `Epsilon.EpsilonMapStatement` and the five statements that
`EpsilonMapStatement` takes as premises (`LocalDefectStatement`, `PatchStatement`,
`DetectionStatement`, `EvaluationStatement`, `EvaluationGermStatement`). It also
assumes local data `Epsilon.GeometricData` and a comparison map `θE − θO` prescribed
away from a compact set of parameters (`Epsilon.Away`). Suppose `θE f` and `θO f`
satisfy `HasSpectrum` for `π` for every test `f`. Then, for every `f`, the class
`Epsilon.epsilon … f` satisfies `HasSpectrum` for `π` and for its span. It is also
the class of a Schwartz representative with regular orbital integrals `IE(f) − I(f)`.

`EpsilonSchwartzStatement` asserts both statements under two premises. The first is
`EpsilonSpectrum.CorrectionSpectrumStatement`, the spectral properties of a class
plus or minus compact corrections. The second is `Schwartz.ClassCoefficientStatement`.
Its first clause identifies the height coefficients of the class of `φ` with those of
`φ` for the pulled-back distributions.

## Relation to the source

The source deduces (6) and (7) from VIII.1.8 and VIII.3.6, which give these
properties for the compact theta maps. Here those properties are the hypotheses on
`θ f`, or on `θE f` and `θO f`. The compactly supported summand and the passage to
the span of `π` come from `CorrectionSpectrumStatement`. The representative is the
linear representative of `Epsilon.Realizes`. Its Schwartz property is the property
VIII.1.7 asks of a function in \(I_{ac}(\tilde M(F),\omega)\), stated for the
distributions `T ∘ q₀` with `T ∈ π`. The statements do not construct the compact theta
maps and do not prove their spectral properties. The pole condition says only that
the poles lie on coroot rays, as in VIII.1.8(2).
