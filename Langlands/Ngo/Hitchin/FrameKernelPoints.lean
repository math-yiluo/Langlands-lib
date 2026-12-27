import Langlands.Ngo.Hitchin.FrameKernelQuotient
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

/-! # The quotient represents the kernel of forgetting the frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.Ngo.Hitchin.Framing.FrameKernelQuotient

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J₀ : CommGroupScheme C.left} [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  {T V : Over (Spec (.of Ω))} (Q : FrameKernelQuotient X J₀ p x)
  (he : ∀ T, Function.Injective (markedEvaluation X J₀ p x T))

local notation "M" => markedGroup X J₀ p x
local notation "RF" => rigidifiedGroups X J₀ p x
local notation "F" => (RF) ⋙ forget CommGrpCat
local notation "q₀" => Q.q.hom.hom
local notation "B" => Spec (CommRingCat.of Ω)

attribute [local instance] flat surj lfp

theorem eq_iff (a b : T ⟶ (M).X) :
    a ≫ q₀ = b ≫ q₀ ↔ unitClassHom X J₀ p x T a = unitClassHom X J₀ p x T b := by
  have h := Q.kernel (a * b⁻¹)
  rwa [MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv, mul_inv_eq_one,
    mul_inv_eq_one] at h

include he in
private theorem sheaf : CategoryTheory.Presheaf.IsSheaf (fppfTopology B) (F) :=
  (CategoryTheory.Presheaf.isSheaf_of_iso_iff (rigidifiedGroupsForget X J₀ p x)).mpr
    (rigidifiedClasses_isSheaf X J₀ p x he)

private theorem descend {S : Scheme.{u}} {D E : Over S} (q : D ⟶ E)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]
    {G : (Over S)ᵒᵖ ⥤ CommGrpCat.{u+1}}
    (hs : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) (G ⋙ forget CommGrpCat))
    (u : ∀ T, (T ⟶ D) → G.obj (op T))
    (hn : ∀ {T V} (f : V ⟶ T) (g : T ⟶ D), G.map f.op (u T g) = u V (f ≫ g))
    (heq : ∀ {T} (a b : T ⟶ D), a ≫ q = b ≫ q → u T a = u T b) :
    ∃ y : G.obj (op E), ∀ {T} (g : T ⟶ D), G.map (g ≫ q).op y = u T g := by
  have hc : ∀ {Z} (a b : Z ⟶ D), a ≫ q = b ≫ q →
      G.map a.op (u D (𝟙 _)) = G.map b.op (u D (𝟙 _)) := by
    intro Z a b hab
    rw [hn, hn, Category.comp_id, Category.comp_id, heq a b hab]
  obtain ⟨y, hy, _⟩ := Presieve.isSheafFor_singleton.mp (isSheafFor_singleton hs q)
    (u D (𝟙 D)) hc
  change G.map q.op y = u D (𝟙 _) at hy
  refine ⟨y, fun {T} g => ?_⟩
  refine (ConcreteCategory.congr_hom (G.map_comp q.op g.op) y).trans ?_
  change G.map g.op (G.map q.op y) = _
  rw [hy, hn, Category.comp_id]

include he in
private theorem exists_universal :
    ∃ y : (RF).obj (op Q.group.X), ∀ {T : Over B} (g : T ⟶ (M).X),
      (RF).map (g ≫ q₀).op y = unitClassHom X J₀ p x T g :=
  descend q₀ (sheaf he) (fun T => unitClassHom X J₀ p x T)
    (fun f g => unitClassHom_natural X J₀ p x f g) (fun a b => (Q.eq_iff a b).mp)

/-- The framed class given by a point of the quotient, by descent from the marked group. -/
def point (a : T ⟶ Q.group.X) : (RF).obj (op T) :=
  (RF).map a.op (Q.exists_universal he).choose

theorem point_natural (f : V ⟶ T) (a : T ⟶ Q.group.X) :
    (RF).map f.op (Q.point he a) = Q.point he (f ≫ a) := by
  exact ConcreteCategory.congr_hom ((RF).map_comp a.op f.op).symm (Q.exists_universal he).choose

theorem point_q (g : T ⟶ (M).X) :
    Q.point he (g ≫ q₀) = unitClassHom X J₀ p x T g :=
  (Q.exists_universal he).choose_spec g

private theorem localPair {G : (Over B)ᵒᵖ ⥤ Type (u+1)}
    (hs : CategoryTheory.Presheaf.IsSheaf (Scheme.fppfTopology.over B) G)
    (a b : T ⟶ Q.group.X) (r s : G.obj (op T))
    (h : ∀ (V : Over B) (f : V ⟶ T) (g g' : V ⟶ (M).X),
      g ≫ q₀ = f ≫ a → g' ≫ q₀ = f ≫ b → G.map f.op r = G.map f.op s) : r = s := by
  have hl := isLocallySurjective_schemeYoneda_map q₀
  have hc := (fppfTopology B).intersection_covering
    (hl.imageSieve_mem (U := T) (ULift.up.{u+1} a))
    (hl.imageSieve_mem (U := T) (ULift.up.{u+1} b))
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp hs) _ hc).isSeparatedFor.ext
  rintro V f ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩
  exact h V f g.down g'.down (congrArg ULift.down hg) (congrArg ULift.down hg')

theorem point_injective : Function.Injective (Q.point (T := T) he) := by
  intro a b hab
  suffices ULift.up.{u+1} a = ULift.up b from congrArg ULift.down this
  apply Q.localPair (((schemeSheaf B).obj Q.group.X).property) a b
  intro V f g g' hg hg'
  apply ULift.ext
  change f ≫ a = f ≫ b
  rw [← hg, ← hg', Q.eq_iff, ← Q.point_q he, ← Q.point_q he, hg, hg',
    ← Q.point_natural, ← Q.point_natural, hab]

theorem point_mul (a b : T ⟶ Q.group.X) :
    Q.point he (a * b) = Q.point he a * Q.point he b := by
  apply Q.localPair (sheaf he) a b
  intro V f g g' hg hg'
  change (RF).map f.op (Q.point he (a * b)) = (RF).map f.op (Q.point he a * Q.point he b)
  rw [map_mul, point_natural, point_natural, point_natural, MonObj.comp_mul,
    ← hg, ← hg', ← MonObj.mul_comp, point_q, point_q, point_q, map_mul]

/-- The map to framed classes respects multiplication. -/
def pointHom (T : Over B) : (T ⟶ Q.group.X) →* (RF).obj (op T) :=
  MonoidHom.mk' (Q.point he) (Q.point_mul he)

variable (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t)))
  (centralizer X J₀ p))

theorem projection_point (a : T ⟶ Q.group.X) : projectionHom x P T (Q.point he a) = 1 := by
  suffices ULift.up.{u+1} (projectionHom x P T (Q.point he a)) =
      ULift.up (1 : T ⟶ P.group.X) from congrArg ULift.down this
  apply Q.localPair (((schemeSheaf B).obj P.group.X).property) a a
  intro V f g _ hg _
  apply ULift.ext
  change f ≫ projectionHom x P T (Q.point he a) = f ≫ (1 : T ⟶ P.group.X)
  rw [MonObj.comp_one, ← projectionHom_natural, point_natural, ← hg, point_q,
    projectionHom_unitClass]

private theorem glue {S : Scheme.{u}} {D W : Over S} {G : (Over S)ᵒᵖ ⥤ CommGrpCat.{u+1}}
    (hs : CategoryTheory.Presheaf.IsSheaf (fppfTopology S) (G ⋙ forget CommGrpCat))
    (u : ∀ {T}, (T ⟶ D) → G.obj (op T))
    (hn : ∀ {T V} (f : V ⟶ T) (g : T ⟶ D), G.map f.op (u g) = u (f ≫ g))
    (hi : ∀ T, Function.Injective (u (T := T))) (y : G.obj (op W))
    (hc : ∀ R : Sieve W, (∀ (V : Over S) (f : V ⟶ W) (a : V ⟶ D),
      u a = G.map f.op y → R f) → R ∈ fppfTopology S W) :
    ∃ a : W ⟶ D, u a = y := by
  let R : Sieve W := {
    arrows := fun V f => ∃ a : V ⟶ D, u a = G.map f.op y
    downward_closed := by
      rintro V Z f ⟨a, ha⟩ g
      refine ⟨g ≫ a, ?_⟩
      rw [← hn, ha]
      exact ConcreteCategory.congr_hom (G.map_comp f.op g.op).symm y }
  have hR := hc R (fun _ _ a ha => ⟨a, ha⟩)
  let x : Presieve.FamilyOfElements ((schemeYoneda S).obj D) R.arrows :=
    fun _ _ h => ULift.up h.choose
  have hx : x.Compatible := by
    rintro V V' Z g g' f f' hf hf' e
    apply ULift.ext
    change g ≫ hf.choose = g' ≫ hf'.choose
    apply hi Z
    rw [← hn, ← hn, hf.choose_spec, hf'.choose_spec]
    exact (ConcreteCategory.congr_hom (G.map_comp f.op g.op).symm y).trans
      ((congrArg (fun z : Z ⟶ W => G.map z.op y) e).trans
        (ConcreteCategory.congr_hom (G.map_comp f'.op g'.op) y))
  obtain ⟨a, ha, _⟩ :=
    ((isSheaf_iff_isSheaf_of_type _ _).mp (((schemeSheaf S).obj D).property) R hR) x hx
  refine ⟨a.down, (((isSheaf_iff_isSheaf_of_type _ _).mp hs) R hR).isSeparatedFor.ext ?_⟩
  intro V f hf
  have e : f ≫ a.down = hf.choose := congrArg ULift.down (ha f hf)
  change G.map f.op (u a.down) = G.map f.op y
  rw [hn, e, hf.choose_spec]

include he Q in
private theorem glue_point (y : (RF).obj (op T))
    (hc : ∀ R : Sieve T, (∀ (V : Over B) (f : V ⟶ T) (a : V ⟶ Q.group.X),
      Q.point he a = (RF).map f.op y → R f) → R ∈ fppfTopology B T) :
    ∃ a : T ⟶ Q.group.X, Q.point he a = y :=
  glue (sheaf he) (D := Q.group.X) (W := T) (fun a => Q.point he a)
    (fun f g => Q.point_natural he f g) (fun _ => Q.point_injective he) y hc

/-- The quotient represents the whole kernel on arbitrary test schemes. -/
theorem exists_point_iff (y : (RF).obj (op T)) :
    (∃ a : T ⟶ Q.group.X, Q.point he a = y) ↔ projectionHom x P T y = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Q.projection_point he P a
  intro hy
  apply Q.glue_point he y
  intro R hR
  apply cover_unitClass x P y hy R
  intro V f g hg
  exact hR V f (g ≫ q₀) ((Q.point_q he g).trans hg)

/-- The functorial identification with the kernel of the homomorphism on classes. -/
def kernelEquiv (T : Over B) : (T ⟶ Q.group.X) ≃* (projectionHom x P T).ker :=
  MulEquiv.ofBijective ((Q.pointHom he T).codRestrict _ (Q.projection_point he P)) (by
    constructor
    · intro a b e
      exact Q.point_injective he (congrArg Subtype.val e)
    · intro y
      obtain ⟨a, ha⟩ := (Q.exists_point_iff he P y.val).mpr y.property
      exact ⟨a, Subtype.ext ha⟩)

theorem kernelEquiv_natural (f : V ⟶ T) (a : T ⟶ Q.group.X) :
    (RF).map f.op (Q.kernelEquiv he P T a).val = (Q.kernelEquiv he P V (f ≫ a)).val :=
  Q.point_natural he f a

end Langlands.Ngo.Hitchin.Framing.FrameKernelQuotient
