# Hecke word action for smooth Eisenstein convolutions

`LineWordAction.of_smooth_induced` starts with a scalar word identity for the induced convolutions and a standard expansion for the convolution by each left-finite test. It deduces the same word action on the imaginary Eisenstein line for smooth adelic tests, assuming continuity of the inducing and Eisenstein functions there.

Fix the inverse image at infinity of the chosen maximal compact. Use one continuous weight of finite left translate span to average the initial test and every word test. After twisting, the induced action is a right convolution. The formula `rightConvolution_leftCompactKernelAverage` therefore transports the original scalar identity to the averages. Cancellation of the nonzero height power returns to induced convolution.

The averaged kernels are left finite by `kpTruncationCompactAverage`. Apply `LineWordAction.of_induced` to them. On the Eisenstein side this gives an identity of integrals against every such weight. The compact translates of each convolution are continuous, so `CompactHeightAverage.eq_of_finiteWeights` identifies the two continuous functions. Evaluation at the identity gives the desired scalar relation.
