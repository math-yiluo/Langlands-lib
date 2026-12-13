# Scaling a twisted trace

`HasTrace.const_mul` scales the trace-class integrated operator by the same
complex number as the test function. Integrability and the vectorwise integral
identity follow from scalar multiplication of the Bochner integral. The trace
value follows from `operatorTrace_smul`.

Taking the scalar to be the inverse of the cohomological trace is the
normalization in Clozel's formula (3.16).
[Clozel 1991, pp. 113–114](https://www.numdam.org/articles/10.1007/BF02699257/)
