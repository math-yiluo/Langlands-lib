import Langlands.Representation.Parahoric.Coefficients.Descent
import Langlands.Representation.Parahoric.Coefficients.Inflation

/-! # Parahoric functors at a compatible finite quotient -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Langlands.Parahoric.Coefficients
open CategoryTheory SmoothRep Compact

universe u v w
variable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G] (I : Iwahori G)
variable {I} (P : I.Level) [IsTopologicalGroup G]

/-- A representation of `L` trivial on `L ⊓ K`, as a representation of the
quotient middle group. -/
abbrev descendL (M : SmoothRep.{v,u,w} k I.L)
    (hM : ∀ l : I.L, l.val ∈ P.K → ∀ m : M, M.representation l m = m) : SmoothRep.{v,u,w} k P.levi :=
  descend P.hom.qL P.surjectiveL M
    fun l hl => hM l ((QuotientGroup.eq_one_iff l.val).mp (congrArg Subtype.val hl))

/-- A representation of `G` trivial on `K`, as a representation of `G ⧸ K`. -/
abbrev descendG (N : SmoothRep.{v,u,w} k G) (hN : ∀ g ∈ P.K, ∀ n : N, N.representation g n = n) :
    SmoothRep.{v,u,w} k (G ⧸ P.K) :=
  descend P.hom.q P.surjective N
    fun g hg => hN g ((QuotientGroup.eq_one_iff g).mp hg)

theorem descendG_apply (N : SmoothRep.{v,u,w} k G)
    (hN : ∀ g ∈ P.K, ∀ n : N, N.representation g n = n) (g : G) :
    (descendG P N hN).representation (P.hom.q g) = N.representation g :=
  descendRep_apply _ P.surjective N (fun g hg => hN g ((QuotientGroup.eq_one_iff g).mp hg)) g

theorem descendL_apply (M : SmoothRep.{v,u,w} k I.L)
    (hM : ∀ l : I.L, l.val ∈ P.K → ∀ m : M, M.representation l m = m) (l : I.L) :
    (descendL P M hM).representation (P.hom.qL l) = M.representation l :=
  descendRep_apply _ P.surjectiveL M (fun l hl =>
    hM l ((QuotientGroup.eq_one_iff l.val).mp (congrArg Subtype.val hl))) l

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hG : InvertibleProOrder k G)

/-- Inflation for restriction at a compatible level. -/
def resLevel :
    pull P.hom.q P.hom.cont ⋙ res I.pair hG ≅
      res P.pair (hG.quotient P.K) ⋙ pull P.hom.qL P.hom.contL :=
  resInfl P.hom hG (hG.quotient P.K)

/-- Inflation for induction at a compatible level. -/
def indLevel :
    pull P.hom.qL P.hom.contL ⋙ ind I.pair hG ≅
      ind P.pair (hG.quotient P.K) ⋙ pull P.hom.q P.hom.cont :=
  indInfl P.hom hG (hG.quotient P.K) P.surjective I.isProduct P.isProduct

/-- Inflation for restriction between two compatible levels. -/
def resTransition (Q : I.Level) (h : P.K ≤ Q.K) :
    pull (P.transition Q h).q (P.transition Q h).cont ⋙ res P.pair (hG.quotient P.K) ≅
      res Q.pair (hG.quotient Q.K) ⋙ pull (P.transition Q h).qL (P.transition Q h).contL :=
  resInfl (P.transition Q h) (hG.quotient P.K) (hG.quotient Q.K)

/-- Inflation for induction between two compatible levels. -/
def indTransition (Q : I.Level) (h : P.K ≤ Q.K) :
    pull (P.transition Q h).qL (P.transition Q h).contL ⋙ ind P.pair (hG.quotient P.K) ≅
      ind Q.pair (hG.quotient Q.K) ⋙ pull (P.transition Q h).q (P.transition Q h).cont :=
  indInfl (P.transition Q h) (hG.quotient P.K) (hG.quotient Q.K)
    (P.transition_surjective Q h) P.isProduct Q.isProduct

/-- Restriction of a representation trivial on `K`, computed at level `P`. -/
def resOfLevel (N : S k G) (hN : ∀ g ∈ P.K, ∀ n : N, N.representation g n = n) :
    (res I.pair hG).obj N ≅ (pull P.hom.qL P.hom.contL).obj
      ((res P.pair (hG.quotient P.K)).obj (descendG P N hN)) :=
  (res I.pair hG).mapIso (descendIso P.hom.q P.surjective P.hom.cont N
    fun g hg => hN g ((QuotientGroup.eq_one_iff g).mp hg)).symm ≪≫
    (resLevel P hG).app _

/-- Induction of a representation trivial on `L ⊓ K`, computed at level `P`. -/
def indOfLevel (M : S k I.L) (hM : ∀ l : I.L, l.val ∈ P.K → ∀ m : M, M.representation l m = m) :
    (ind I.pair hG).obj M ≅ (pull P.hom.q P.hom.cont).obj
      ((ind P.pair (hG.quotient P.K)).obj (descendL P M hM)) :=
  (ind I.pair hG).mapIso (descendIso P.hom.qL P.surjectiveL P.hom.contL M
    fun l hl => hM l ((QuotientGroup.eq_one_iff l.val).mp (congrArg Subtype.val hl))).symm ≪≫
    (indLevel P hG).app _

/-- Averages of a module trivial on `K` can be taken in `G ⧸ K`. -/
theorem avg_level (N : S k G) (hN : ∀ g ∈ P.K, ∀ n : N, N.representation g n = n)
    (A : Subgroup G) (x : N) :
    avg hG N A x = avg (hG.quotient P.K) (descendG P N hN) (A.map P.hom.q) x :=
  avg_transport hG (hG.quotient P.K) N A (descendG P N hN) _ P.hom.q rfl LinearMap.id
    (fun g y => (LinearMap.congr_fun (descendG_apply P N hN g) y).symm) x

/-- Ordered projection onto the restriction image at level `P`. -/
theorem project_level (N : S k G) (hN : ∀ g ∈ P.K, ∀ n : N, N.representation g n = n) (x : N) :
    (hom (project I.pair hG N) x).val =
      (hom (project P.pair (hG.quotient P.K) (descendG P N hN)) x).val := by
  rw [project_val, project_val, avg_level P hG N hN, avg_level P hG N hN]
  rfl

/-- The normalized double sum computing restriction. -/
theorem project_level_finite [Fintype P.pair.U] [Fintype P.pair.V]
    (N : S k G) (hN : ∀ g ∈ P.K, ∀ n : N, N.representation g n = n) (x : N) :
    (hom (project I.pair hG N) x).val =
      (Fintype.card P.pair.U : k)⁻¹ • ∑ u : P.pair.U,
        (descendG P N hN).representation u.val ((Fintype.card P.pair.V : k)⁻¹ •
          ∑ v : P.pair.V, (descendG P N hN).representation v.val x) :=
  (project_level P hG N hN x).trans
    (project_finite P.pair (hG.quotient P.K) (descendG P N hN) x)

/-- The normalized double sum computing the standard operator on inflated functions. -/
theorem standard_level_finite [Fintype P.pair.U] [Fintype P.pair.V] (M : S k P.levi)
    (f : (functions P.levi.subtype).obj M) (g : G) :
    ev I.L.subtype ((pull P.hom.qL P.hom.contL).obj M) g
        (hom ((standard I.pair hG).app ((pull P.hom.qL P.hom.contL).obj M))
          (hom (inflFun P.hom M) f)) =
      (Fintype.card P.pair.U : k)⁻¹ • ∑ u : P.pair.U,
        (Fintype.card P.pair.V : k)⁻¹ • ∑ v : P.pair.V,
          ev P.levi.subtype M (u.val * v.val * P.hom.q g) f :=
  (congrArg (ev I.L.subtype ((pull P.hom.qL P.hom.contL).obj M) g)
    (standard_inflFun P.hom hG (hG.quotient P.K) M f)).trans
    ((ev_inflFun P.hom M _ g).trans (standard_finite P.pair (hG.quotient P.K) M f _))

section Restriction
variable (N : S k G) (hN : ∀ g ∈ P.K, ∀ n : N, N.representation g n = n)

/-- The inverse level comparison leaves the vector unchanged. -/
theorem resOfLevel_inv_val (y : (res P.pair (hG.quotient P.K)).obj (descendG P N hN)) :
    (hom (resOfLevel P hG N hN).inv y).val = y.val :=
  resInflInv_val P.hom hG (hG.quotient P.K) (descendG P N hN) y

/-- Restriction at level `P` uses the same vectors. -/
theorem resOfLevel_hom_val (x : (res I.pair hG).obj N) :
    (hom (resOfLevel P hG N hN).hom x).val = x.val := by
  have he : hom (resOfLevel P hG N hN).inv (hom (resOfLevel P hG N hN).hom x) = x :=
    congrArg (fun f => hom f x) (resOfLevel P hG N hN).hom_inv_id
  exact (resOfLevel_inv_val P hG N hN _).symm.trans (congrArg Subtype.val he)

/-- The comparison intertwines the quotient maps onto the two ordered images. -/
theorem resOfLevel_project (x : N) :
    hom (resOfLevel P hG N hN).hom (hom (project I.pair hG N) x) =
      hom (project P.pair (hG.quotient P.K) (descendG P N hN)) x :=
  Subtype.ext ((resOfLevel_hom_val P hG N hN _).trans (project_level P hG N hN x))

theorem resOfLevel_natural (N' : S k G) (hN' : ∀ g ∈ P.K, ∀ n : N', N'.representation g n = n)
    (f : N ⟶ N') :
    (res I.pair hG).map f ≫ (resOfLevel P hG N' hN').hom =
      (resOfLevel P hG N hN).hom ≫ (pull P.hom.qL P.hom.contL).map
        ((res P.pair (hG.quotient P.K)).map (descendMap P.hom.q P.surjective
          (fun g hg => hN g ((QuotientGroup.eq_one_iff g).mp hg))
          (fun g hg => hN' g ((QuotientGroup.eq_one_iff g).mp hg)) f)) := by
  apply hom_ext
  intro x
  exact Subtype.ext ((resOfLevel_hom_val P hG N' hN' (hom ((res I.pair hG).map f) x)).trans
    (congrArg (hom f) (resOfLevel_hom_val P hG N hN x)).symm)

end Restriction

section Induction
variable (M : S k I.L) (hM : ∀ l : I.L, l.val ∈ P.K → ∀ m : M, M.representation l m = m)

/-- The inverse comparison composes with the quotient map. -/
theorem indOfLevel_inv_ev (f : (ind P.pair (hG.quotient P.K)).obj (descendL P M hM)) (g : G) :
    ev I.L.subtype M g (hom (indOfLevel P hG M hM).inv f).val =
      ev P.levi.subtype (descendL P M hM) (P.hom.q g) f.val := rfl

/-- Every function in the induced image factors through the level. -/
theorem indOfLevel_hom_ev (f : (ind I.pair hG).obj M) (g : G) :
    ev P.levi.subtype (descendL P M hM) (P.hom.q g) (hom (indOfLevel P hG M hM).hom f).val =
      ev I.L.subtype M g f.val := by
  have he : hom (indOfLevel P hG M hM).inv (hom (indOfLevel P hG M hM).hom f) = f :=
    congrArg (fun u => hom u f) (indOfLevel P hG M hM).hom_inv_id
  exact (indOfLevel_inv_ev P hG M hM _ g).symm.trans
    (congrArg (ev I.L.subtype M g) (congrArg Subtype.val he))

theorem indOfLevel_natural (M' : S k I.L)
    (hM' : ∀ l : I.L, l.val ∈ P.K → ∀ m : M', M'.representation l m = m) (f : M ⟶ M') :
    (ind I.pair hG).map f ≫ (indOfLevel P hG M' hM').hom =
      (indOfLevel P hG M hM).hom ≫ (pull P.hom.q P.hom.cont).map
        ((ind P.pair (hG.quotient P.K)).map (descendMap P.hom.qL P.surjectiveL
          (fun l hl => hM l ((QuotientGroup.eq_one_iff l.val).mp (congrArg Subtype.val hl)))
          (fun l hl => hM' l ((QuotientGroup.eq_one_iff l.val).mp (congrArg Subtype.val hl))) f)) := by
  apply hom_ext
  intro x
  apply Subtype.ext
  apply ev_ext
  intro g
  obtain ⟨g, rfl⟩ := P.surjective g
  exact (indOfLevel_hom_ev P hG M' hM' (hom ((ind I.pair hG).map f) x) g).trans
    (congrArg (hom f) (indOfLevel_hom_ev P hG M hM x g)).symm

end Induction

end Langlands.Parahoric.Coefficients
