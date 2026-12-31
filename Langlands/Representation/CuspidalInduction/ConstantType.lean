import Langlands.Representation.CuspidalInduction.ExchangeStep
/-! Parahoric induction of the trivial representation for an arbitrary
closed product. No order of a finite quotient enters the argument. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep CategoryTheory
universe u v

theorem Carries.irred {G : Type u} [Group G] {H : Type v} [Group H]
    {V W : Type*} [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
    {π : Representation κ G V} {σ : Representation κ H W} {a : V ≃ₗ[κ] W}
    (c : Carries π σ a) (h : π.IsIrreducible) : σ.IsIrreducible := by
  have atTop : IsAtom (⊤ : Subrepresentation π) := isSimpleOrder_iff_isAtom_top.mp h
  apply isSimpleOrder_iff_isAtom_top.mpr
  rw [← c.subIso.map_top]
  exact c.atom atTop

namespace Blocks
variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]

def Constant (N : S κ L) : Prop := ∀ l v, N.representation l v = v

def trivialize (N : S κ L) (G : Type u) [Group G] [TopologicalSpace G] : S κ G :=
  (pull (1 : G →* L) continuous_const).obj N

theorem trivial_action (N : S κ L) : Constant (trivialize N G) := by
  intro g v
  change N.representation 1 v = v
  rw [map_one];rfl

theorem trivial_irred (N : S κ L) (hi : N.IsIrreducible) (h : Constant N) :
    (trivialize N G).IsIrreducible := by
  have e (l : L) (g : G) (x : N) :
      N.representation l x = (trivialize N G).representation g x :=
    (h l x).trans (trivial_action N g x).symm
  have c : Carries N.representation (trivialize N G).representation (LinearEquiv.refl κ N) :=
    ⟨fun l => ⟨1,e l 1⟩,fun g => ⟨1,e 1 g⟩⟩
  exact c.irred hi

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hG : InvertibleProOrder κ G)
    {ι : L →* G} (D : Parahoric.Pair ι)

theorem trivial_project (X : S κ G) (h : Constant X) (v : X) :
    (hom (project D hG X) v).val = v := by
  rw [project_val D hG,avg_id hG X D.V (x := v) (fun g _ => h g v),
    avg_id hG X D.U (x := v) (fun g _ => h g v)]

def trivial_res (X : S κ G) (h : Constant X) : (res D hG).obj X ≅ (pull ι D.cont).obj X :=
  (SmoothRep.mkIso ((hom (project D hG X)).ofBijective
    ⟨fun x y e => (trivial_project hG D X h x).symm.trans ((congrArg Subtype.val e).trans
      (trivial_project hG D X h y)),project_surjective D hG X⟩)).symm

def constant_res (N : S κ L) (h : Constant N) :
    (res D hG).obj (trivialize N G) ≅ N :=
  let i : (pull ι D.cont).obj (trivialize N G) ⟶ N :=
    ofHom { toLinearMap := LinearMap.id
            isIntertwining' l := LinearMap.ext fun x =>
              (trivial_action N (ι l) x).trans (h l x).symm }
  trivial_res hG D _ (trivial_action N) ≪≫ SmoothRep.mkIso ((hom i).ofBijective Function.bijective_id)

variable (hL : InvertibleProOrder κ L)
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    (p : D.IsProduct) (N : S κ L) (hi : N.IsIrreducible) (h : Constant N)

include hL p hi h in
theorem trivial_ind : Constant ((ind D hG).obj N) := by
  obtain ⟨e⟩ := (recovery hG hL D p N hi (trivialize N G) (trivial_irred N hi h)).mpr
    ⟨constant_res hG D N h⟩
  intro g x
  apply (SmoothRep.equivOfIso e).injective
  exact ((hom e.hom).isIntertwining _ _ g x).trans (trivial_action N g _)

end Blocks
end CuspidalInduction
