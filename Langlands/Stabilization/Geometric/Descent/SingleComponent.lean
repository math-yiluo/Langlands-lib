import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # The one-component case of the frame condition -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric.Descent.SingleComponent

section Field

variable {F : Type u} [Field F] [CharZero F]

/-- For a simply connected semisimple group both structural maps may be identities. -/
def ofSimplyConnected {G : GroupScheme (Spec (CommRingCat.of F))}
    (h : IsSimplyConnected G) : Component F where
  G := G
  reductive := h.isSemisimple.isConnectedReductive
  der := G
  d := 𝟙 G
  derived := ⟨(derivedSubgroup_total_admissible G).1,
    (SubgroupFunctor.range_id G).trans (semisimplePerfect F G h.isSemisimple).symm⟩
  sc := G
  π := 𝟙 G
  cover := by
    refine ⟨h.isSemisimple, h, isCentralIsogeny_id G, ?_⟩
    intro H q hH hq
    have : IsIso q := h.central_isogeny_isIso H q hH hq
    refine ⟨inv q, IsIso.inv_hom_id q, ?_⟩
    intro a ha
    apply (cancel_mono q).mp
    rw [ha, IsIso.inv_hom_id]

variable (C : Component F)

private def identityIso (G : GroupScheme (Spec (CommRingCat.of F))) :
    LocalGroupIso G G (barSpec F) where
  toFun _ := MulEquiv.refl _
  naturality _ _ _ := rfl

/-- The identity frame on a family indexed by the unit type. -/
def frame : Frame (fun _ : Unit => C) where
  ψ _ _ := identityIso C.G
  ψsc _ _ := identityIso C.sc
  lift _ _ _ _ _ := rfl
  u _ _ _ := 1
  locallyConstant _ _ := IsLocallyConstant.const _
  inner _ _ _ _ a x := by
    change x = MulAut.conj (C.project (a ≫ (1 : barSpec F ⟶ C.sc.X))) x
    rw [Component.project, MonObj.comp_one, MonObj.one_comp, map_one]
    rfl
  comp _ _ _ _ _ _ := rfl
  comp_u _ _ _ _ := (one_mul _).symm

theorem frame_mem : (frame C).Equivalent (frame C) := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro i j T a x
    change x = MulAut.conj (C.project (a ≫ (1 : barSpec F ⟶ C.sc.X))) x
    rw [Component.project, MonObj.comp_one, MonObj.one_comp, map_one]
    rfl
  · intro i j σ
    rw [MonObj.comp_one, inv_one, one_mul, mul_one]

/-- The multiple group with the entire inner class of the identity frame. -/
def multiple : MultipleGroup F where
  Index := Unit
  nonempty := inferInstance
  finite := inferInstance
  component _ := C
  frames := {f | (frame C).Equivalent f}
  isClass := ⟨frame C, frame_mem C, fun _ => Iff.rfl⟩

theorem diagonal {I : Type} {A : I → Component F} (f : Frame A) (i : I)
    (σ : Field.absoluteGaloisGroup F) : f.u i i σ = 1 := by
  apply ((f.ψsc i i).toFun (𝟙 _)).injective
  rw [map_one]
  exact mul_right_cancel ((f.comp_u i i i σ).symm.trans (one_mul _).symm)

/-- Only the trivial class occurs after projection from the simply connected cover. -/
def trivialImage : Prop :=
  ∀ c, Frame.IsCocycle C c → Frame.SameImage C c (fun _ => 1)

theorem isK_iff : (multiple C).IsK ↔ trivialImage C := by
  constructor
  · intro h c hc
    obtain ⟨j, hj, _⟩ := (h (frame C) (frame_mem C)).2 () c hc
    exact hj
  · intro h f _
    change Frame (fun _ : Unit => C) at f
    change Frame.IsK (I := Unit) (C := fun _ => C) f
    have hu (i j : Unit) : f.u i j = (fun _ => 1) := by
      rw [Subsingleton.elim j i]
      exact funext (diagonal f i)
    constructor
    · intro i j
      rw [hu]
      exact ⟨IsLocallyConstant.const _, fun σ τ => by rw [MonObj.comp_one, mul_one]⟩
    · intro i c hc
      refine ⟨(), ?_, fun _ _ => Subsingleton.elim _ _⟩
      change Frame.SameImage C c (f.u i ())
      rw [hu]
      exact h c hc

def family (h : trivialImage C) : KFamily F :=
  ⟨multiple C, (isK_iff C).mpr h⟩

variable {K : Type u} [Field K] [CharZero K] [Algebra F K]

/-- On the identity frames compatibility follows from preservation of the unit. -/
def localization {D : Component K} (b : ClosureMap F K) (l : ComponentLocalization C D) :
    Localization (multiple C) (multiple D) where
  closure := b
  index _ := ()
  component _ := l
  compatible := by
    refine ⟨frame C, frame_mem C, frame D, frame_mem D, fun _ _ _ _ _ => rfl, ?_⟩
    intro i j σ
    change l.forgetSC (1 : barSpec K ⟶ D.sc.X) = b.embed ≫ (1 : barSpec F ⟶ C.sc.X)
    rw [ComponentLocalization.forgetSC, MonObj.one_comp, map_one, MonObj.comp_one]

end Field

section Global

variable {F : Type u} [Field F] [NumberField F] {C : Component F}
  {D : ∀ v : Place F, Component (AtPlace F v)}

theorem injective_atPlace (l : ∀ v, ComponentLocalization C (D v)) :
    Function.Injective (fun y v => (l v).atPlace y) := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  intro x y h
  apply AdelicGroupPoints.ext_atPlace
  intro v
  have hi : Function.Injective (rationalPoints.map (l v).iso.hom) := by
    intro a b hab
    have h' := congrArg (rationalPoints.map (l v).iso.inv) hab
    simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id] using h'
  have hv := (GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).symm.injective
    (hi (congrFun h v))
  cases v <;> exact hv

/-- Use the scalar extension of the component to the adele ring as the model. -/
def product (l : ∀ v, ComponentLocalization C (D v)) : RestrictedComponent D where
  model := (GroupScheme.baseChange (algebraBaseMap F (Adeles F))).obj C.G
  fiber v := (AtPlace.throughAdeles F v C.G).symm ≪≫ (l v).iso

/-- Assemble a singleton global family from the local isomorphisms, compact open
subgroups and their restricted product property. -/
def global (h : trivialImage C) (hD : ∀ v, trivialImage (D v))
    (b : ∀ v : Place F, ClosureMap F (AtPlace F v))
    (l : ∀ v, ComponentLocalization C (D v))
    (U : ∀ v : FinitePlace F, Subgroup (D (.inr v)).points)
    (hU : ∀ v, letI := (D (.inr v)).pointTopology
               IsCompact (U v : Set (D (.inr v)).points) ∧
                 IsOpen (U v : Set (D (.inr v)).points))
    (hr : ∀ x : ∀ v, (D v).points,
      (∃ y : AdelicGroupPoints F C.G, ∀ v, (l v).atPlace y = x v) ↔
        ∀ᶠ v : FinitePlace F in Filter.cofinite, x (.inr v) ∈ U v) :
    GlobalKGroup F where
  toKFamily := family C h
  localGroup v := family (D v) (hD v)
  localization v := localization C (b v) (l v)
  components := by
    constructor
    · exact fun _ _ _ => @Subsingleton.elim Unit _ _ _
    · exact fun _ => ⟨(), funext fun _ => @Subsingleton.elim Unit _ _ _⟩
  onto _ := fun _ => ⟨(), funext fun _ => @Subsingleton.elim Unit _ _ _⟩
  oneToOne _ _ := fun _ _ _ => @Subsingleton.elim Unit _ _ _
  integral v _ := U v
  compactOpen v _ := hU v
  product _ := product l
  identification _ := {
    iso := Iso.refl _
    specializes := by
      intro v
      change (l v).iso = AtPlace.throughAdeles F v C.G ≪≫
        (GroupScheme.baseChange (AtPlace.base F v)).mapIso (Iso.refl _) ≪≫ (product l).fiber v
      ext
      simp [product]
    injective := injective_atPlace l
    restricted := hr }

end Global

end Langlands.Stabilization.Geometric.Descent.SingleComponent
