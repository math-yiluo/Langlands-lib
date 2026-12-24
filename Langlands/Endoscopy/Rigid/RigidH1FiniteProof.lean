import Langlands.Endoscopy.Rigid.RigidH1FiniteReduction
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteProof

/-! # Finiteness of `H¹(u → W, Z → G)` (Kaletha 2016, Lemma 3.4)

For a finite extension `F` of `ℚ_p`, for `F ≅ ℝ` or for `F ≅ ℂ`, an affine algebraic group `G`
over `F` and a finite central subgroup scheme `Z → G`, the set `H¹(u → W, Z → G)` is finite
(T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), Lemma 3.4).
-/

namespace Langlands.Endoscopy.Rigid

universe u

/-- Kaletha 2016, Lemma 3.4: `H¹(u → W, Z → G)` is finite. The reduction
`rigidH1FiniteReduction` (finiteness of `Hom(u, Z)^Γ` and injection of the fibres of the
restriction map into the `H¹` of inner forms of `G`) applied to Borel–Serre for inner forms
(`LocalDuality.innerFormH1Finite`). -/
theorem rigidH1Finite : RigidH1FiniteStatement.{u} :=
  rigidH1FiniteReduction LocalDuality.innerFormH1Finite

end Langlands.Endoscopy.Rigid
