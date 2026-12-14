# Smooth compact tests with nonnegative Fourier transforms

`HasNonnegativeFourier` requires the integral of a real test against each continuous circle character to be a nonnegative real number. Fix additive Haar measure on a finite-dimensional real normed vector space.

For a real continuous function of compact support, convolve it with its reflection. Multiplication by a character turns the convolution into the convolution of the modulated function with its conjugate reflection. Integration gives the squared norm of the integral of the modulated function. Taking a nonnegative smooth compact function equal to one on the given compact set and at zero gives a smooth compact autocorrelation positive on that set. Indeed the convolution integrand at each such point is positive there and is nonnegative everywhere.

`HasNonnegativeFourier.norm_integral_cutoff` considers an integral over a pair of variables with a continuous phase that is a character in the second variable for each fixed first variable. When the second factor has nonnegative Fourier transform and the first factor is nonnegative, the norm of the integral cannot increase after multiplying the first factor by a continuous cutoff in [0,1]. Fubini reduces this to pointwise comparison after integrating in the second variable.
