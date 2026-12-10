# The difference equation along a compact holomorphic hull exhaustion

`exists_sections_sub_of_hullExhaustion` solves \(b_n - b_{n+1}|_{A_n} = a_n\) for an arbitrary sequence of sections \(a_n\) of a coherent analytic module on the interiors \(A_n\) of the compact exhaustion.

For each compact, choose a finite generating row on a neighborhood. Lift the next row over a neighborhood of the smaller compact and restrict its coefficients to \(A_n\). These coefficients form a transition matrix \(T_n\). Compactness gives a bound \(B_n > 0\) on its row sums of absolute values. Choose \(w_0 = 1\) and \(w_{n+1} = w_n/B_n\).

Starting with \(s_0 = 0\), lift \(s_n-a_{n+1}\) into coefficients for the next generating row near the smaller compact. Approximate each coefficient by a global scalar section to obtain an \(s_{n+1}\) on the neighborhood of the next compact. The difference \(s_n-a_{n+1}-s_{n+1}\), restricted to \(A_n\), is represented in the next row by an error column \(v_n\) bounded by \(2^{-n}w_{n+1}\). The analytic coefficient series yields columns \(c_n\) with \(c_n=T_n(v_n+c_{n+1}|_{A_n})\). Evaluating \(c_n\) in the \(n\)-th row gives a section \(r_n\) whose adjacent difference is the represented error. The required section is \(a_n+s_n|_{A_n}-r_n\).

The use of bounded coefficient lifts and successive analytic approximations follows Cartan's argument in *Séminaire Henri Cartan*, 1951–1952, exposé 19, §§4–5. [Numdam](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
