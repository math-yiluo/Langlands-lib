# Logarithms of the root coordinates at a chamber wall

This is an internal change of variables for the integral in AGIKMS v3 §1.7 (pp. 24–25) at a rank one step of §§2.1–2.3. It works with the actual inversion subspace of the lift. The argument uses `Wall.radical_line`, the exponential chart `WeylLift.reverseExpHomeomorph` and uniqueness of additive Haar measure.

`UpperLog` is a real linear equivalence from the root field to the reverse space whose exponential agrees with the upper unipotent. `exists_of_images` constructs it from `RootImages` when the upper range is the exponential set of this space. The exponential chart is injective, and equality of the ranges gives a bijection. On a real line through a field element, the one parameter subgroup law gives homogeneity of the logarithm. The scaled exponentials commute by the upper unipotent multiplication law. Consequently the logarithms commute in the ambient algebra, so exponentiation takes their sum to the product. Injectivity gives additivity.

`params` pulls the inversion basis back to the root field with indices adjusted to the real dimension. The parameters are distinct. For an identity target label, `basis_image` identifies their upper images with the exponential basis set used in `RootBases.VectorVolume`.

For any additive Haar measure on the field, `rootVolume` assumes the parallelepiped of these parameters has real volume $r^n$ in real dimension $n$. Its image by the linear equivalence is the inversion basis parallelepiped. Haar uniqueness and finiteness on compact sets identify the linear pushforward with $r^n$ times basis Haar. Mapping along the quotient exponential gives `RootBases.rootVolume`. This calculation leaves the choice of field measure to the application.
