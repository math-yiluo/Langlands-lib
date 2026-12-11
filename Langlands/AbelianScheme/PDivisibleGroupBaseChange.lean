import Langlands.AbelianScheme.PDivisibleGroupFunctor
import Langlands.Geometry.FormalGroup.PDivisibleBaseChangeCoherence

/-! # Base change of the abelian p-divisible group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open GroupScheme GroupScheme.HomScheme

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (p : ℕ) [Fact p.Prime]

local notation "R₀" => CommRingCat.of R
local notation "S₀" => CommRingCat.of S
local notation "b" => specBase R S
local notation "pn" n:max => ((p ^ n : ℕ) : ℤ)

/-- Pulling back the p-power kernel tower is the same as forming it after base change. -/
def pDivisibleGroupBaseChangeIso (A : AbelianScheme (Spec R₀)) :
    (A.pDivisibleGroup p).baseChange (S := S) ≅ ((baseChange b).obj A).pDivisibleGroup p :=
  PDivisibleGroup.isoOfInclusionDiagrams (NatIso.ofComponents
    (fun n => GroupScheme.CommGroupScheme.isoOfGroupIso
      (GroupScheme.torsionBaseChangeIso b A.toGrp (pn n))) (by
    intro m n i
    let d := pow_dvd_pow p (leOfHom i)
    let P := (Over.pullback b).mapGrp
    change Additive.ofMul (P.map (torsionInclusionOfDvd (H := A.toGrp) d) ≫
        (GroupScheme.torsionBaseChangeIso b A.toGrp (pn n)).hom) =
      Additive.ofMul ((GroupScheme.torsionBaseChangeIso b A.toGrp (pn m)).hom ≫
        torsionInclusionOfDvd (H := P.obj A.toGrp) d)
    apply congrArg Additive.ofMul
    apply torsion_hom_ext (pn n)
    simp only [Category.assoc, GroupScheme.torsionBaseChangeIso_hom_ι, torsionInclusionOfDvd_ι]
    change P.map (torsionInclusionOfDvd (H := A.toGrp) d) ≫ P.map (torsionι A.toGrp (pn n)) =
      P.map (torsionι A.toGrp (pn m))
    rw [← P.map_comp, torsionInclusionOfDvd_ι]))

@[simp]
theorem pDivisibleGroupBaseChangeIso_hom_app_toMul (A : AbelianScheme (Spec R₀)) (n : ℕ) :
    (((pDivisibleGroupBaseChangeIso (S := S) p A).hom).app n).toMul =
      (GroupScheme.torsionBaseChangeIso b A.toGrp (pn n)).hom := rfl

@[simp]
theorem pDivisibleGroupBaseChangeIso_inv_app_toMul (A : AbelianScheme (Spec R₀)) (n : ℕ) :
    (((pDivisibleGroupBaseChangeIso (S := S) p A).inv).app n).toMul =
      (GroupScheme.torsionBaseChangeIso b A.toGrp (pn n)).inv := rfl

/-- The kernel tower comparison is natural in the abelian scheme. -/
def pDivisibleGroupBaseChangeNatIso :
    pDivisibleGroupFunctor R₀ p ⋙ PDivisibleGroup.baseChangeFunctor R S p ≅
      baseChange b ⋙ pDivisibleGroupFunctor S₀ p :=
  NatIso.ofComponents (pDivisibleGroupBaseChangeIso p) (by
    intro A B f
    apply PDivisibleGroup.Hom.ext
    intro n
    apply Additive.toMul.injective
    exact GroupScheme.torsionMap_baseChange b (groupHom f) (pn n))

end Langlands.AbelianScheme
