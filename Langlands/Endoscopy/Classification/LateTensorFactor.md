# A simultaneous product of local characters

The spectral expansion on product tests in Arthur §7.4 and Mok §8.4
requires a single coefficient for all the variable tests on each
automorphic copy. `LateTensorFactorStatement` formulates this step for
`IdentityTensor`. It combines the one-place operator identity of
`LatePlaceProductStatement` with the two local character identities
of `LateCopyFactorStatement`.

`IdentityTensor.AtPlaces` requires distinct finite places, the specified
local projections in the tensor coordinates, and a remaining coordinate
trivial on each included place group. The tensor already specifies the
product measure and a fixed convolution square in the remaining factor.
Assume that each tensor test acts by a trace class operator on the copy.
The statement gives local occurrences in that same copy and a scalar
\(b\in\mathbb C\) independent of the entire tuple. The trace is
\[
  b\prod_i \Theta_{\sigma_i}(f_i|_{H_i}),
\]
where \(H_i\) is the identity subgroup and \(\sigma_i\) is its connected
label. After the prescribed component averages on the tests the trace is
\[
  b\left(\prod_i c_i\right)\prod_i\Theta_{\pi_i}(f_i).
\]
Here \(\pi_i\) is the full label of the discrete term built from that
occurrence, and each \(c_i\) is \(1\) or \(1/2\). The assertion allows
zero traces and the empty family. Positivity of \(b\) is a separate
question.
