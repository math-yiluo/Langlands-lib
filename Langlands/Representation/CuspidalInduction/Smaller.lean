import Langlands.Representation.Parahoric.Coefficients.Ordered
/-! Passage to smaller factors. The smaller pair is viewed in the same
compact group via inclusion. The split injection is natural and intertwines
every common normalizer. No commutativity of the averages is used. -/
noncomputable section
namespace CuspidalInduction.Small
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Parahoric.Coefficients Langlands.Compact Langlands.SmoothRep CategoryTheory
universe u
variable {G L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group L] [TopologicalSpace L] {ι : L →* G}
    [T2Space G] [TotallyDisconnectedSpace G]
    (D : Parahoric.Pair ι) (hG : InvertibleProOrder κ G) (N : S κ G) (P Q : Subgroup G)

def ordered : Module.End κ N := (avg hG N P).comp (avg hG N Q)
abbrev SmallSpace := LinearMap.range (ordered hG N P Q)

def alpha (q : Q ≤ D.V) : (res D hG).obj N →ₗ[κ] SmallSpace hG N P Q :=
  ((avg hG N P).comp ((avg hG N D.V).comp (hom (op D hG N)).range.toSubmodule.subtype)).codRestrict _
    (fun x => ⟨avg hG N D.V x.val,by
      change avg hG N P (avg hG N Q (avg hG N D.V x.val)) = avg hG N P (avg hG N D.V x.val)
      exact congrArg (avg hG N P) (avg_of_le' hG N q x.val)⟩)

def beta : SmallSpace hG N P Q →ₗ[κ] (res D hG).obj N :=
  (hom (project D hG N)).toLinearMap.comp ((avg hG N D.U).comp (SmallSpace hG N P Q).subtype)

theorem square (p : P ≤ D.U) (q : Q ≤ D.V) (x : (res D hG).obj N) :
    beta D hG N P Q (alpha D hG N P Q q x) = hom ((resOp D hG).app N) (hom ((resOp D hG).app N) x) := by
  apply Subtype.ext
  change avg hG N D.U (avg hG N D.V (avg hG N D.U (avg hG N P (avg hG N D.V x.val)))) =
    avg hG N D.U (avg hG N D.V (avg hG N D.U (avg hG N D.V x.val)))
  rw [avg_of_le hG N p]

variable (prod : D.IsProduct)

def inv : Module.End κ ((res D hG).obj N) := (hom ((resAut D hG prod).inv.app N)).toLinearMap

theorem left (x : (res D hG).obj N) : inv D hG N prod (hom ((resOp D hG).app N) x) = x := by
  have h : (resAut D hG prod).hom.app N ≫ (resAut D hG prod).inv.app N = 𝟙 ((res D hG).obj N) :=
    (resAut D hG prod).hom_inv_id_app N
  exact congrArg (fun f : (res D hG).obj N ⟶ (res D hG).obj N => hom f x) h

def retraction : SmallSpace hG N P Q →ₗ[κ] (res D hG).obj N :=
  (inv D hG N prod).comp ((inv D hG N prod).comp (beta D hG N P Q))

theorem split (p : P ≤ D.U) (q : Q ≤ D.V) :
    Function.LeftInverse (retraction D hG N P Q prod) (alpha D hG N P Q q) := by
  intro x
  change inv D hG N prod (inv D hG N prod (beta D hG N P Q (alpha D hG N P Q q x))) = _
  rw [square D hG N P Q p q,left,left]

include prod in
theorem injective (p : P ≤ D.U) (q : Q ≤ D.V) : Function.Injective (alpha D hG N P Q q) :=
  (split D hG N P Q prod p q).injective

theorem alpha_natural (q : Q ≤ D.V) {M : S κ G} (f : N ⟶ M) (x : (res D hG).obj N) :
    hom f (alpha D hG N P Q q x).val = (alpha D hG M P Q q (hom ((res D hG).map f) x)).val := by
  change hom f (avg hG N P (avg hG N D.V x.val)) = avg hG M P (avg hG M D.V (hom f x.val))
  exact (avg_natural hG P (hom f) _).trans (congrArg (avg hG M P) (avg_natural hG D.V (hom f) x.val))

theorem alpha_equivariant (q : Q ≤ D.V) (l : L)
    (hp : ι l ∈ Subgroup.normalizer (P : Set G)) (x : (res D hG).obj N) :
    (alpha D hG N P Q q (((res D hG).obj N).representation l x)).val =
    N.representation (ι l) (alpha D hG N P Q q x).val := by
  change avg hG N P (avg hG N D.V (N.representation (ι l) x.val)) =
    N.representation (ι l) (avg hG N P (avg hG N D.V x.val))
  exact (congrArg (avg hG N P) (avg_normalizer hG N D.V (D.normV l) x.val)).trans
    (avg_normalizer hG N P hp _)

theorem retract_natural {M : S κ G} (f : N ⟶ M)
    (x : SmallSpace hG N P Q) (y : SmallSpace hG M P Q) (h : hom f x.val = y.val) :
    hom ((res D hG).map f) (retraction D hG N P Q prod x) = retraction D hG M P Q prod y := by
  have inv_f (v : (res D hG).obj N) :
      hom ((res D hG).map f) (inv D hG N prod v) = inv D hG M prod (hom ((res D hG).map f) v) :=
    congrArg (fun k : (res D hG).obj N ⟶ (res D hG).obj M => hom k v) ((resAut D hG prod).inv.naturality f).symm
  have beta_f : hom ((res D hG).map f) (beta D hG N P Q x) = beta D hG M P Q y := by
    apply Subtype.ext
    change hom f (avg hG N D.U (avg hG N D.V (avg hG N D.U x.val))) =
      avg hG M D.U (avg hG M D.V (avg hG M D.U y.val))
    rw [avg_natural hG D.U (hom f), avg_natural hG D.V (hom f), avg_natural hG D.U (hom f),h]
  exact (inv_f _).trans (congrArg (inv D hG M prod) ((inv_f _).trans (congrArg (inv D hG M prod) beta_f)))

theorem retract_equivariant (l : L) (x y : SmallSpace hG N P Q)
    (h : N.representation (ι l) x.val = y.val) :
    ((res D hG).obj N).representation l (retraction D hG N P Q prod x) = retraction D hG N P Q prod y := by
  have equiv (v : (res D hG).obj N) :
      ((res D hG).obj N).representation l (inv D hG N prod v) =
        inv D hG N prod (((res D hG).obj N).representation l v) :=
    ((hom ((resAut D hG prod).inv.app N)).isIntertwining _ _ l v).symm
  have bet : ((res D hG).obj N).representation l (beta D hG N P Q x) = beta D hG N P Q y := by
    apply Subtype.ext
    change N.representation (ι l) (avg hG N D.U (avg hG N D.V (avg hG N D.U x.val))) =
      avg hG N D.U (avg hG N D.V (avg hG N D.U y.val))
    rw [← h,avg_normalizer hG N D.U (D.normU l),avg_normalizer hG N D.V (D.normV l),
      avg_normalizer hG N D.U (D.normU l)]
  exact (equiv _).trans (congrArg (inv D hG N prod) ((equiv _).trans (congrArg (inv D hG N prod) bet)))

end CuspidalInduction.Small
