# Local components of the Gauss root character

In the rank-two calculation of Kazhdan and Patterson, *Metaplectic forms*, §II.3, pp. 131 and 134, the Gauss character is recovered from the local factors of the root-power Hecke character and the Borel modulus. `kpGaussRootLocalValue` is the product over \(S\) and infinity of the inverse local root characters multiplied by the factors \(|z|_v^{-n}\), where the absolute value at an infinite place includes its local degree.

For the root-power character \(\chi^{-1}|\cdot|^{-n}\) attached to a Gauss character with Hecke extension \(\chi\), the norm factors in this product cancel. The defining local product for the Hecke extension then gives the Gauss character evaluated on the \(n\)-th powers of the input coordinates. The root-power character is also unramified outside \(S\) because both the inverse Hecke extension and the norm power are unramified there.
