import Langlands.Representation.CuspidalInduction.PureSystem.Tests
import Langlands.Representation.CuspidalInduction.PureSystem.Labels

/-! Comparison of the pointwise simple classes on two flats at a common germ. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]

/-- Read off the actual conjugating map on two abstract objects from translated copies. -/
theorem copies_conjugate {H J : Subgroup G} {g : G} (k : MovesGroup g H J)
    (X : S κ G) (M : Subrepresentation (X.representation.comp H.subtype))
    {A : S κ H} {B : S κ J}
    (a : A ≅ (Factors.restricted H X.isSmooth).subrepresentation M)
    (b : B ≅ (Factors.restricted J X.isSmooth).subrepresentation
      ((conjugate_action g k).shift M)) :
    ∃ f : A ≃ₗ[κ] B, ∀ (i : H) x,
      f (A.representation i x) = B.representation ⟨_,(k _).mp i.property⟩ (f x) := by
  let R := (conjugate_action (π := X.representation) g k).shift M
  let t : M.toSubmodule ≃ₗ[κ] R.toSubmodule :=
    (translateBy X.representation g).submoduleMap M.toSubmodule
  refine ⟨((equivOfIso a).toLinearEquiv.trans t).trans (equivOfIso b.symm).toLinearEquiv,?_⟩
  intro i x
  let j : J := ⟨_,(k _).mp i.property⟩
  change hom b.inv (t (hom a.hom (A.representation i x))) =
    B.representation j (hom b.inv (t (hom a.hom x)))
  rw [(hom a.hom).isIntertwining _ _ i]
  refine Eq.trans ?_ ((hom b.inv).isIntertwining _ _ j (t (hom a.hom x)))
  apply congrArg (hom b.inv)
  apply Subtype.ext
  change X.representation g (X.representation i.val (hom a.hom x).val) =
    X.representation (g*i.val*g⁻¹) (X.representation g (hom a.hom x).val)
  exact congrArg (fun r : Module.End κ X => r (hom a.hom x).val)
    (((map_mul X.representation g i.val).symm).trans
      ((congrArg X.representation (inv_mul_cancel_right (g*i.val) g).symm).trans
        (map_mul X.representation (g*i.val*g⁻¹) g)))

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {T : Type v} [MulAction G T] {K : T → Subgroup G} [∀ z, CompactSpace (K z)]
  (units : ∀ z, InvertibleProOrder κ (K z)) (op : ∀ z, IsOpen (K z : Set G))
  (move : ∀ g : G, ∀ z, MovesGroup g (K z) (K (g • z)))
  {F B : FlatModel K} {x : T}

include op in
/-- The single transporter in `Reach` works for every point on the first flat. -/
theorem exchange_classes (D : F.Reach B x) (hx : x ∈ F.pts) (hx' : x ∈ B.pts)
    {N : S κ F.L} {Y : S κ B.L} (sn : N.IsIrreducible) (sy : Y.IsIrreducible)
    (same : inducedAt units F x hx N ≅ inducedAt units B x hx' Y)
    (z : T) (hz : z ∈ F.pts) :
    let M := inducedAt units F z hz N
    let P := inducedAt units B (D.g • z) (D.maps z hz) Y
    ∃ f : M ≃ₗ[κ] P, ∀ (i : K z) w,
      f (M.representation i w) = P.representation ⟨_,(move D.g z _).mp i.property⟩ (f w) := by
  let _ := F.compact
  let _ := B.compact
  have sx := inducedAt_simple units F hx sn
  have sz := inducedAt_simple units F hz sn
  obtain ⟨X,⟨A,ha,⟨a⟩⟩,⟨C,hc,⟨c⟩⟩⟩ := simultaneous_copies (units x) (units z) (op x) (op z) sx sz
  have swap (w : T) (hw : w ∈ B.pts) :
      (B.atPt w hw).part (units w) X.isSmooth Y = (D.aligned w hw).part (units w) X.isSmooth Y :=
    Blocks.compatible (units w) ((B.atPt w hw).levi_units (units w)) _ _
      (B.atPt w hw).product Y (Factors.restricted (K w) X.isSmooth)
      (D.compatible w hw) (D.aligned w hw).product
  have left := (Blocks.atom_iff (X := Factors.restricted (K x) X.isSmooth) (units x) sx A ha).mpr ⟨a⟩
  have right : A.toSubmodule ≤ (D.aligned x hx').part (units x) X.isSmooth Y := by
    rw [← swap]
    exact (Blocks.atom_iff (X := Factors.restricted (K x) X.isSmooth) (units x)
      (inducedAt_simple units B hx' sy) A ha).mpr ⟨same.symm ≪≫ a⟩
  have levi := (F.atPt x hx).germ_levi (units x) (D.aligned x hx') X.isSmooth sn sy ha
    left right D.group D.levi (D.pos.inf D.group.normal) (D.neg.inf D.group.normal)
  have k := move D.g z
  have trans := (F.atPt z hz).transport (units z) (units (D.g • z)) (D.aligned _ (D.maps z hz))
    X.isSmooth sn sy k (D.pos.inf k) (D.neg.inf k) levi
  have start := (Blocks.atom_iff (X := Factors.restricted (K z) X.isSmooth) (units z) sz C hc).mpr ⟨c⟩
  let t := conjugate_action (π := X.representation) D.g k
  have dest : (t.shift C).toSubmodule ≤
      (B.atPt _ (D.maps z hz)).part (units _) X.isSmooth Y := by
    rw [swap]
    rintro _ ⟨w,hw,rfl⟩
    exact trans (start hw)
  obtain ⟨b⟩ := (Blocks.atom_iff (X := Factors.restricted (K (D.g • z)) X.isSmooth) (units _)
    (inducedAt_simple units B (D.maps z hz) sy) _ (t.atom hc)).mp dest
  exact copies_conjugate k X C c b

end CuspidalInduction.LocalCenter
