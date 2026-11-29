import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁]

attribute [local irreducible] condensedArtinSchreierSheaf

private theorem nonempty_upperStarObjIsoOfComp
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
    {X Y Z : Scheme.{u}} (q : X ⟶ Y) (q₁ : X ⟶ Z) (g : Z ⟶ Y)
    (h : q = q₁ ≫ g)
    {E : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj R Y)}
    {E₁ : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj R Z)}
    (e : (CondensedRing.upperStar R g).obj E ≅ E₁) :
    Nonempty ((CondensedRing.upperStar R q).obj E ≅ (CondensedRing.upperStar R q₁).obj E₁) :=
  ⟨eqToIso (congrArg (fun t => (CondensedRing.upperStar R t).obj E) h) ≪≫
    (CondensedRing.upperStarComp R q₁ g).app E ≪≫
    (CondensedRing.upperStar R q₁).mapIso e⟩

private theorem nonempty_affineLinePullbackIsoOfBaseMap
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
    {X S S₁ : Scheme.{u}} (p : X ⟶ S) (p₁ : X ⟶ S₁)
    (s : S₁ ⟶ S) (hs : p = p₁ ≫ s)
    (v : PUnit.{u + 1} → Γ(X, ⊤))
    {E : Mod (Sheaf (Scheme.ProEt.topology (AffineSpace PUnit.{u + 1} S)) Ab.{u + 1})
      (condensedRingObj R (AffineSpace PUnit.{u + 1} S))}
    {E₁ : Mod (Sheaf (Scheme.ProEt.topology (AffineSpace PUnit.{u + 1} S₁)) Ab.{u + 1})
      (condensedRingObj R (AffineSpace PUnit.{u + 1} S₁))}
    (e : (CondensedRing.upperStar R (AffineSpace.map PUnit.{u + 1} s)).obj E ≅ E₁) :
    Nonempty ((CondensedRing.upperStar R (AffineSpace.homOfVector p v)).obj E ≅
      (CondensedRing.upperStar R (AffineSpace.homOfVector p₁ v)).obj E₁) :=
  nonempty_upperStarObjIsoOfComp R _ _ _
    ((congrArg (fun q => AffineSpace.homOfVector q v) hs).trans
        (AffineSpace.homOfVector_map p₁ s v).symm) e

/-- A comparison of the two character sheaves on the affine line induces a comparison of
Artin–Schreier sheaves of the same global function on a scheme over both fields. -/
theorem nonempty_artinSchreierSheafOfIsoOfLineChange
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
    {X : Scheme.{u}} [p : X.Over (Spec (.of k))] [p₁ : X.Over (Spec (.of k₁))]
    (s : Spec (.of k₁) ⟶ Spec (.of k))
    (hs : X ↘ Spec (.of k) = (X ↘ Spec (.of k₁)) ≫ s)
    (b : Γ(X, ⊤)) (χ : AddChar k (MonObj.Γ R)) (χ₁ : AddChar k₁ (MonObj.Γ R))
    (e : (CondensedRing.upperStar R (AffineSpace.map PUnit.{u + 1} s)).obj
        (condensedArtinSchreierSheaf R k χ) ≅ condensedArtinSchreierSheaf R k₁ χ₁) :
    Nonempty (condensedArtinSchreierSheafOf R k X χ b ≅
      condensedArtinSchreierSheafOf R k₁ X χ₁ b) :=
  nonempty_affineLinePullbackIsoOfBaseMap R (X ↘ Spec (.of k)) (X ↘ Spec (.of k₁)) s hs (fun _ ↦ b) e

end Langlands.Henniart.Laumon
