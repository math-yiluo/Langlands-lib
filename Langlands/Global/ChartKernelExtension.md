# Extending kernel limits across an exceptional set

`HasVanishingKernelError` expresses an iterated estimate for a sequence of cutoff tests. For each cutoff the absolute weighted difference from the original test is bounded by an integrable function depending on the kernel index. Its integral has a limit as the kernel index varies, and those limits tend to zero along the cutoff sequence.

`HasVanishingKernelError.extend` assumes the kernel limit formula for all the cutoff tests and their absolute values. The cutoffs start at zero, converge to the test almost everywhere for the target measure, and are dominated in norm by the test. The weighted tests are integrable for the source measure.

The zeroth error majorizes all weighted cutoff norms. Passing to the limit for the absolute values gives a common bound for the integrals of the cutoff norms for the target measure. Fatou's lemma gives integrability of the original test. Dominated convergence now controls the target integrals. For a prescribed error, first fix a cutoff with small limiting error and target integral difference, then use convergence for that cutoff and its error majorant.
