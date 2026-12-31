import Langlands.Representation.CuspidalInduction.SimpleTest
/-! The pure projection, defined by the two distinct adjunctions. -/
noncomputable section
namespace CuspidalInduction.Components
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.SmoothRep Langlands.Compact Langlands.Parahoric.Coefficients CategoryTheory
universe u
variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    {ι : L →* G} (D : Parahoric.Pair ι) (hG : InvertibleProOrder κ G) (hL : InvertibleProOrder κ L) (p : D.IsProduct) (N : S κ G)

def unit : N ⟶ (ind D hG).obj ((res D hG).obj N) := (rightAdj D hG hL).unit.app N

def counit (p : D.IsProduct) : (ind D hG).obj ((res D hG).obj N) ⟶ N := (leftAdj D hG hL p).counit.app N

def proj (p : D.IsProduct) : N ⟶ N := unit D hG hL N ≫ counit D hG hL N p

def E (p : D.IsProduct) : Module.End κ N := (hom (proj D hG hL N p)).toLinearMap

theorem inverse (v : (ind D hG).obj ((res D hG).obj N)) :
    hom (unit D hG hL N) (hom (counit D hG hL N p) v) = v :=
  congrArg (fun f : (ind D hG).obj ((res D hG).obj N) ⟶ (ind D hG).obj ((res D hG).obj N) => hom f v)
    (counit_unit D hG hL p N)

theorem embedding : Function.Injective (hom (counit D hG hL N p)) :=
  Function.LeftInverse.injective (g := hom (unit D hG hL N)) (inverse D hG hL p N)

theorem applied (v : N) : E D hG hL N p v = hom (counit D hG hL N p) (hom (unit D hG hL N) v) := rfl

theorem fixes (v : (ind D hG).obj ((res D hG).obj N)) :
    E D hG hL N p (hom (counit D hG hL N p) v) = hom (counit D hG hL N p) v :=
  congrArg (hom (counit D hG hL N p)) (inverse D hG hL p N v)

theorem idem (v : N) : E D hG hL N p (E D hG hL N p v) = E D hG hL N p v :=
  fixes D hG hL p N _

theorem range_eq : LinearMap.range (E D hG hL N p) = (hom (counit D hG hL N p)).toLinearMap.range := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨hom (unit D hG hL N) x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,fixes D hG hL p N x⟩

theorem natural {M : S κ G} (f : N ⟶ M) (x : N) :
    hom f (E D hG hL N p x) = E D hG hL M p (hom f x) := by
  let T := (ind D hG).map ((res D hG).map f)
  have h1 : f ≫ unit D hG hL M = unit D hG hL N ≫ T := (rightAdj D hG hL).unit.naturality f
  have h2 : T ≫ counit D hG hL M p = counit D hG hL N p ≫ f := (leftAdj D hG hL p).counit.naturality f
  have h : proj D hG hL N p ≫ f = f ≫ proj D hG hL M p := by
    unfold proj
    rw [Category.assoc,← h2,← Category.assoc f,h1,Category.assoc]
  exact congrArg (fun g : N ⟶ M => hom g x) h

theorem intertwines (g : G) (x : N) :
    E D hG hL N p (N.representation g x) = N.representation g (E D hG hL N p x) :=
  (hom (proj D hG hL N p)).isIntertwining _ _ g x

theorem restricted : (res D hG).map (proj D hG hL N p) = 𝟙 _ := by
  change (res D hG).map ((rightAdj D hG hL).unit.app N ≫ (leftCounit D hG hL p).app N) = _
  rw [Functor.map_comp,res_rightUnit D hG hL p,res_leftCounit D hG hL,Iso.inv_hom_id_app]
  rfl

theorem fix_ordered (x : N) : E D hG hL N p (avg hG N D.U (avg hG N D.V x)) = avg hG N D.U (avg hG N D.V x) := by
  have h := congrArg (fun f : (res D hG).obj N ⟶ (res D hG).obj N => hom f (hom (project D hG N) x))
    (restricted D hG hL p N)
  exact congrArg Subtype.val h

theorem on_simple (irr : N.IsIrreducible) (active : Nontrivial ((res D hG).obj N))
    (x : N) : E D hG hL N p x = x := by
  obtain ⟨v,rfl⟩ := (leftCounit_bijective D hG hL p N irr).2 x
  exact fixes D hG hL p N v

theorem kills (trivial : Subsingleton ((res D hG).obj N)) (x : N) : E D hG hL N p x = 0 := by
  have eq : hom (unit D hG hL N) x = 0 := by
    apply Subtype.ext
    apply ev_ext
    exact fun _ => Subsingleton.elim _ _
  rw [applied,eq,map_zero]

theorem complementary (x : N) :
    hom (unit D hG hL N) (E D hG hL N p x) = hom (unit D hG hL N) x :=
  inverse D hG hL p N _

end CuspidalInduction.Components
