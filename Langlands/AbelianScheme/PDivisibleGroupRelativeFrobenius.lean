import Langlands.AbelianScheme.PDivisibleGroupBaseChange
import Langlands.AbelianScheme.RelativeFrobenius

/-! # Relative Frobenius on the abelian p-divisible group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.AbelianScheme

open GroupScheme GroupScheme.HomScheme

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]

local notation "R₀" => CommRingCat.of R
local notation "pn" n:max => ((p ^ n : ℕ) : ℤ)

section Frobenius

variable [Algebra R R]

/-- The iterate of relative Frobenius on the actual abelian kernel tower. -/
def pDivisibleGroupRelativeFrobenius (hR : (p : Γ(Spec R₀, ⊤)) = 0) (m : ℕ)
    (hf : specBase R R = (Spec R₀).iterateFrobenius (Fact.out : p.Prime) hR m)
    (A : AbelianScheme (Spec R₀)) :
    A.pDivisibleGroup p ⟶ (A.pDivisibleGroup p).baseChange (S := R) :=
  (pDivisibleGroupFunctor R₀ p).map (relativeFrobenius (Fact.out : p.Prime) hR m hf A) ≫
    (pDivisibleGroupBaseChangeIso (S := R) p A).inv

/-- In the pullback model of each kernel, the first projection of the induced
relative Frobenius is the absolute Frobenius of the kernel scheme. -/
theorem pDivisibleGroup_relativeFrobenius_fst (hR : (p : Γ(Spec R₀, ⊤)) = 0) (m : ℕ)
    (hf : specBase R R = (Spec R₀).iterateFrobenius (Fact.out : p.Prime) hR m)
    (A : AbelianScheme (Spec R₀)) (n : ℕ) :
    ((pDivisibleGroupRelativeFrobenius p hR m hf A).app n).toMul.hom.hom.left ≫
      pullback.fst (torsion A.toGrp (pn n)).X.hom (specBase R R) =
      (torsion A.toGrp (pn n)).X.left.iterateFrobenius (Fact.out : p.Prime)
        (Scheme.IsOfCharacteristic.of_hom hR (torsion A.toGrp (pn n)).X.hom) m := by
  let c := specBase R R
  let B := (baseChange c).obj A
  let f := relativeFrobenius (Fact.out : p.Prime) hR m hf A
  let i := torsionι A.toGrp (pn n)
  let j := torsionι B.toGrp (pn n)
  let P := (Over.pullback c).mapGrp
  let e := GroupScheme.torsionBaseChangeIso c A.toGrp (pn n)
  let X := (torsion A.toGrp (pn n)).X
  change (torsionMap (groupHom f) (pn n) ≫ e.inv).hom.hom.left ≫ pullback.fst X.hom c = _
  have : IsClosedImmersion i.hom.hom.left := GroupScheme.torsionι_isClosedImmersion A.toGrp (pn n)
  have he : e.inv.hom.hom.left ≫ (P.map i).hom.hom.left = j.hom.hom.left :=
    congrArg (fun z => z.hom.hom.left) (GroupScheme.torsionBaseChangeIso_inv_ι c A.toGrp (pn n))
  have hi : (P.map i).hom.hom.left ≫ pullback.fst A.X.hom c =
      pullback.fst X.hom c ≫ i.hom.hom.left := by
    change ((Over.pullback c).map i.hom.hom).left ≫ _ = _
    simp [Over.pullback_map_left, X]
  have hmap : (torsionMap (groupHom f) (pn n)).hom.hom.left ≫ j.hom.hom.left =
      i.hom.hom.left ≫ hom f :=
    congrArg (fun z => z.hom.hom.left) (torsionMap_ι (groupHom f) (pn n))
  apply (cancel_mono i.hom.hom.left).mp
  simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc]
  rw [← hi, ← Category.assoc e.inv.hom.hom.left, he, ← Category.assoc _ j.hom.hom.left,
    hmap, Category.assoc, relativeFrobenius_fst (Fact.out : p.Prime) hR m hf]
  exact Scheme.comp_iterateFrobenius (Fact.out : p.Prime) i.hom.hom.left
    (Scheme.IsOfCharacteristic.of_hom hR A.X.hom) (Scheme.IsOfCharacteristic.of_hom hR X.hom) m

end Frobenius

end Langlands.AbelianScheme
