import Langlands.Ngo.CameralRootOpen

/-! # Detecting the split root open on an affine chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme
universe u w z

namespace Langlands.Ngo.Cameral.RootModel

variable {k : Type u} [Field k] {I : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {M : FixedModel k P} (N : RootModel M)

/-- Membership in the root subgroup of the split point functor is factorization
through the given open immersion, hence an inclusion of topological images. -/
lemma mem_iff_range {B : Test k P} (x : fixedPoints k P B) :
    x ∈ rootPoints k P B ↔
      Set.range (M.pointsIso.inv.app B x).left ⊆ Set.range N.incl.hom.hom.left := by
  have := N.immersion
  let y : affinePoints M.group.toGrp B := M.pointsIso.inv.app B x
  have h : M.pointsIso.hom.app B y = x :=
    ConcreteCategory.congr_hom (M.pointsIso.inv_hom_id_app B) x
  have eq (z : affinePoints N.group.toGrp B) :
      z ≫ N.incl.hom.hom = y ↔ (N.pointsIso.hom.app B z).val = x := by
    rw [← show M.pointsIso.hom.app B (z ≫ N.incl.hom.hom) =
      (N.pointsIso.hom.app B z).val from N.incl_app B z]
    exact ⟨fun e => by rw [e, h], fun e =>
      (ConcreteCategory.bijective_of_isIso (M.pointsIso.hom.app B)).1 (e.trans h.symm)⟩
  constructor
  · intro hx
    let z : affinePoints N.group.toGrp B := N.pointsIso.inv.app B ⟨x, hx⟩
    have hz : N.pointsIso.hom.app B z = ⟨x, hx⟩ :=
      ConcreteCategory.congr_hom (N.pointsIso.inv_hom_id_app B) ⟨x, hx⟩
    change Set.range y.left ⊆ _
    rw [← (eq z).mpr (congrArg Subtype.val hz)]
    rintro _ ⟨a, rfl⟩
    exact ⟨z.left a, rfl⟩
  · intro hy
    let j := N.incl.hom.hom
    let z := IsOpenImmersion.lift j.left y.left hy
    have hz : z ≫ j.left = y.left := IsOpenImmersion.lift_fac _ _ _
    let t : affinePoints N.group.toGrp B := Over.homMk z (by
      rw [← Over.w j, ← Category.assoc, hz, Over.w])
    exact ((eq t).mp (by ext1; exact hz)) ▸ (N.pointsIso.hom.app B t).property

local notation "R" => CommRingCat.of (toralInvariants k P)

/-- Map to the split model defined by an element over the algebra of sections. -/
def chartMap (M : FixedModel k P) (T : Over (Spec R)) [IsAffine T.left]
    (x : fixedPoints k P ((algΓ R).obj T).unop) : T.left ⟶ M.group.X.left :=
  T.left.isoSpec.hom ≫ (M.pointsIso.inv.app _ x).left

/-- On a one-point affine test the split root condition detects whether its
point lies in the chart preimage of the open. -/
lemma mem_map_iff {T U : Over (Spec R)} [IsAffine T.left] [IsAffine U.left]
    [Subsingleton U.left] (g : U ⟶ T) (u : U.left)
    (x : fixedPoints k P ((algΓ R).obj T).unop) :
    (fixed k P).map ((algΓ R).map g).unop x ∈ rootPoints k P ((algΓ R).obj U).unop ↔
      chartMap M T x (g.left u) ∈ Set.range N.incl.hom.hom.left := by
  let φ := ((algΓ R).map g).unop
  have h : (M.pointsIso.inv.app _ ((fixed k P).map φ x)).left =
      Spec.map g.left.appTop ≫ (M.pointsIso.inv.app _ x).left :=
    congrArg Over.Hom.left (ConcreteCategory.congr_hom (M.pointsIso.inv.naturality φ) x)
  rw [N.mem_iff_range, h]
  have e : U.left.isoSpec.hom ≫ Spec.map g.left.appTop ≫ (M.pointsIso.inv.app _ x).left =
      g.left ≫ chartMap M T x := Scheme.isoSpec_hom_naturality_assoc _ _
  have he : (Spec.map g.left.appTop ≫ (M.pointsIso.inv.app _ x).left) (U.left.isoSpec.hom u) =
      chartMap M T x (g.left u) := congrArg (fun m : U.left ⟶ M.group.X.left => m u) e
  constructor
  · intro hx
    exact hx ⟨U.left.isoSpec.hom u, he⟩
  · rintro hx _ ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := U.left.isoSpec.hom.surjective a
    obtain rfl := Subsingleton.elim b u
    obtain ⟨q, hq⟩ := hx
    exact ⟨q, hq.trans he.symm⟩

end Langlands.Ngo.Cameral.RootModel
