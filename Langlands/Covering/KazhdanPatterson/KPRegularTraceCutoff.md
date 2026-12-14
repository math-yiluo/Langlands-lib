# Regular cutoffs for covering distribution characters

`kpRegularTraceCutoff σ D m` is a complex linear operator on Schwartz–Bruhat tests on the cover of $\mathrm{GL}_r(F)$, for a nonarchimedean local field of characteristic zero. It cuts a test down to the inverse image of a clopen subset of the regular semisimple locus. Every regular semisimple matrix belongs to all sufficiently late sets in this sequence. The choice depends only on the base field and the rank.

To obtain these sets, exhaust the open regular semisimple locus by compact sets and use `SchwartzBruhat.exists_isClopen_between` on each compact set in the ambient group. The resulting tests are supported over regular semisimple matrices (`kpRegularTraceCutoff_regular`). The cutoffs preserve anti-genuineness (`kpRegularTraceCutoff_antiGenuine`) because multiplication by a coefficient group element leaves the projection unchanged.

For $n$ nonzero in the field, `kpRegularTraceCutoff_tendsto` proves convergence of the distribution evaluations to the original evaluation whenever the distribution is represented by a locally integrable function $\Theta$ for the given Haar measure. Indeed the projected element is regular semisimple almost everywhere, so the integrands eventually agree there. The function $|f\Theta|$ is integrable by compact support and bounds every cutoff integrand, giving dominated convergence.

`kpRegularTraceCutoff_character` applies this argument to each irreducible admissible character in the Steinberg presentation of the KP cover, using `kpCharacterLocalIntegrability`. This is a local consequence of that theorem. The bound in this argument depends on the character.
