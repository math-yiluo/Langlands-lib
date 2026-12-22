import Langlands.Stabilization.Local.Weighted.DescentIndex

/-! # The multiplicity of lifts in endoscopic descent -/

namespace Langlands.Stabilization.Local.Weighted

universe u v

/-- The comparison of the two composite kernel orders, MW II.1.14(4)–(6),
then its consequence for the products of the two descent coefficients. -/
def DescentIndexLaws : Prop :=
  ∀ (T : Type u) [CommGroup T] (C : DescentCenters T),
    let k := Nat.card C.projection.ker
    let m := centerIndex C.M C.M'
    let g := centerIndex C.G C.G'
    let l := centerIndex C.L C.L'
    let r := centerIndex C.R C.R'
    let e := C.G'.relIndex (C.M' ⊓ C.L')
    Function.Surjective C.projection ∧ k = C.G.relIndex (C.M ⊓ C.L) ∧
    k * m * l = r * g * e ∧
    (k ≠ 0 → m ≠ 0 → l ≠ 0 →
      (k : ℂ) * C.weight = endoscopicFactor True r l ∧
      ∀ (A : Type v) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
        (G R M L : Submodule ℝ A), G ≤ M → M ≤ R → G ≤ L → L ≤ R →
        (k : ℂ) * (endoscopicFactor True m g * (descentE G R M L C.G' C.M' C.L' : ℂ)) =
          (descentD G R M L : ℂ) * endoscopicFactor True r l)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.DescentIndexLaws
