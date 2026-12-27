# Finite combinations of orbital integrals on the unrestricted product

The stable variants of the Levi maps in Arthur, *A stable trace formula III*, §3, pp. 39–40, use local rows of orbital values. This module handles the algebra of finite combinations, with the local sets of arguments and coefficients left explicit.

`readOrbits` keeps a test space and Haar frame and applies a linear map to the array of orbital values. The kernel of the original family lies in the new kernel, so `readClasses` is defined on orbital classes. The quotient map is surjective since a representative in the target is already a test in the source. The new values are obtained by applying the linear map to the original values.

Given local rows \(d_i(y_i)\) of finite support, `tensorRows` acts on an array \(z\) by

\[
 (Rz)(y) =
  \sum_{x\in\prod_i\operatorname{supp}(d_i(y_i))}
     \left(\prod_i d_i(y_i)(x_i)\right)z(x).
\]

This formula specifies the action on arbitrary arrays. For \(z(x)=\prod_i z_i(x_i)\), `tensorRows_product` factors the finite sum as the product of the local row evaluations by distributivity. Empty supports are allowed.

For `LeviMeasuredPlaces`, `localRows` applies the local rows to the measured orbitals and `fullRows` applies the displayed sum to the orbital integrals on the full product. `rowValues_eq` proves agreement of the local product construction with this finite global transformation on the span of epsilon representatives. Its generator case evaluates both systems on a pure product and applies `tensorRows_product`. The linearity of all maps gives the span result. `rowClass_values` then identifies these values with those of `rowClass`, obtained by passing from the unrestricted integral class to the quotient for the new rows. The identification of particular rows with stable orbital integrals requires their own local measure and coefficient conventions.
