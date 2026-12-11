import Langlands.AlgebraicGeometry.FiniteEtale.StrictLocalCover
import Langlands.AlgebraicGeometry.FiniteEtale.PointPrecompositionAut

/-! # Equivariant specialization paths through a strictly henselian local ring -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

namespace Langlands.AlgebraicGeometry.FiniteEtale

variable (R : Type u) [CommRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)]

local notation "T" => Spec (CommRingCat.of R)

omit [IsSepClosed (IsLocalRing.ResidueField R)] in
private theorem section_ext {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ T)
    {Y : Cover T} {a b : T ⟶ Y.obj.left} (ha : a ≫ Y.obj.hom = 𝟙 T)
    (hb : b ≫ Y.obj.hom = 𝟙 T) (h : s ≫ a = s ≫ b) : a = b := by
  have : IsOpenImmersion b :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.FieldPointEtaleLift.isOpenImmersion_of_section
      Y.obj.hom b hb
  have : IsClosedImmersion (b ≫ Y.obj.hom) := by rw [hb]; infer_instance
  have : IsClosedImmersion b := IsClosedImmersion.of_comp b Y.obj.hom
  let U := a ⁻¹' Set.range b
  have hU₁ : IsOpen U := b.isOpenMap.isOpen_range.preimage a.continuous
  have hU₂ : IsClosed U := (IsClosedImmersion.isClosedEmbedding b).isClosed_range.preimage a.continuous
  let z := IsLocalRing.closedPoint Ω
  have hz : s z ∈ U := ⟨s z, (congrArg (fun f : Spec (.of Ω) ⟶ Y.obj.left => f z) h).symm⟩
  have hc : IsLocalRing.closedPoint R ∈ U :=
    (IsLocalRing.specializes_closedPoint (s z)).mem_closed hU₂ hz
  have hrange : Set.range a ⊆ Set.range b := by
    rintro _ ⟨x, rfl⟩
    exact (IsLocalRing.specializes_closedPoint x).mem_open hU₁ hc
  let c := IsOpenImmersion.lift b a hrange
  have hcb : c ≫ b = a := IsOpenImmersion.lift_fac _ _ _
  have hc' : c = 𝟙 _ := by
    calc
      c = c ≫ (b ≫ Y.obj.hom) := by rw [hb, Category.comp_id]
      _ = a ≫ Y.obj.hom := by rw [← Category.assoc, hcb]
      _ = 𝟙 _ := ha
  rw [← hcb, hc', Category.id_comp]

variable {S : Scheme.{u}} (q : T ⟶ S)

/-- Every field-valued lift of a point of the strict local scheme comes from
a unique lift of the whole strict local scheme into the finite étale cover. -/
def strictLocalSectionFiberEquiv {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ T)
    (Y : Cover S) : (Over.mk q ⟶ Y.obj) ≃ Fiber (s ≫ q) Y :=
  Equiv.ofBijective
    (fun a => Over.homMk (s ≫ a.left) (by rw [Category.assoc, Over.w a]; rfl)) (by
    let Y' := (pullbackFunctor q).obj Y
    constructor
    · intro a b hab
      have h := congrArg (fun z : Fiber (s ≫ q) Y => z.left) hab
      change s ≫ a.left = s ≫ b.left at h
      have ha : a.left ≫ Y.obj.hom = q := Over.w a
      have hb : b.left ≫ Y.obj.hom = q := Over.w b
      let a' : T ⟶ Y'.obj.left :=
        pullback.lift a.left (𝟙 _) (by rw [Category.id_comp, ha])
      let b' : T ⟶ Y'.obj.left :=
        pullback.lift b.left (𝟙 _) (by rw [Category.id_comp, hb])
      have h' : s ≫ a' = s ≫ b' := by
        apply pullback.hom_ext
        · simpa only [Category.assoc, a', b', pullback.lift_fst] using h
        · simp only [Category.assoc, a', b', pullback.lift_snd]
      have hab' : a' = b' := section_ext R s (Y := Y')
        (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) h'
      apply Over.OverMorphism.ext
      simpa only [a', b', pullback.lift_fst] using
        congrArg (fun f => f ≫ pullback.fst Y.obj.hom q) hab'
    · intro z
      let z' := pullbackFiberEquiv q s (s ≫ q) rfl Y z
      let σ := sectionOfGeometricLift R s Y' z'
      refine ⟨Over.homMk (σ.val ≫ pullback.fst Y.obj.hom q) ?_, ?_⟩
      · rw [Category.assoc, pullback.condition, ← Category.assoc]
        change (σ.val ≫ Y'.obj.hom) ≫ q = q
        rw [σ.property.1, Category.id_comp]
      · apply Over.OverMorphism.ext
        change s ≫ σ.val ≫ pullback.fst Y.obj.hom q = z.left
        rw [← Category.assoc, σ.property.2, pullbackFiberEquiv_apply_left_fst])

@[simp] theorem strictLocalSectionFiberEquiv_apply_left {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ T) (Y : Cover S) (a : Over.mk q ⟶ Y.obj) :
    (strictLocalSectionFiberEquiv R q s Y a).left = s ≫ a.left := rfl

private theorem restrict_comp {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ T)
    {Y Z : Cover S} (f : Y ⟶ Z) (a : Over.mk q ⟶ Y.obj) :
    strictLocalSectionFiberEquiv R q s Z (a ≫ f.hom) =
      strictLocalSectionFiberEquiv R q s Y a ≫ f.hom := by
  apply Over.OverMorphism.ext
  simp only [strictLocalSectionFiberEquiv_apply_left, Over.comp_left, Category.assoc]

variable {Ω Ξ : Type u} [Field Ω] [Field Ξ]
  (s : Spec (.of Ω) ⟶ T) (t : Spec (.of Ξ) ⟶ T)
  (hs : ∀ Y : Cover S, Finite (Fiber (s ≫ q) Y))
  (ht : ∀ Y : Cover S, Finite (Fiber (t ≫ q) Y))

/-- The path transports a geometric lift by extending it to the common
strict local scheme and restricting at the other point. -/
def strictLocalPath :
    fiberFunctor (s ≫ q) hs ≅ fiberFunctor (t ≫ q) ht :=
  NatIso.ofComponents (fun Y => FintypeCat.equivEquivIso
    ((strictLocalSectionFiberEquiv R q s Y).symm.trans
      (strictLocalSectionFiberEquiv R q t Y))) (by
    intro Y Z f
    ext z
    obtain ⟨a, rfl⟩ := (strictLocalSectionFiberEquiv R q s Y).surjective z
    change (strictLocalSectionFiberEquiv R q t Z)
        ((strictLocalSectionFiberEquiv R q s Z).symm
          ((strictLocalSectionFiberEquiv R q s Y) a ≫ f.hom)) =
      (strictLocalSectionFiberEquiv R q t Y)
        ((strictLocalSectionFiberEquiv R q s Y).symm
          ((strictLocalSectionFiberEquiv R q s Y) a)) ≫ f.hom
    rw [← restrict_comp R q s, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      restrict_comp R q t])

@[simp] theorem strictLocalPath_hom_app_section (Y : Cover S) (a : Over.mk q ⟶ Y.obj) :
    (strictLocalPath R q s t hs ht).hom.app Y (strictLocalSectionFiberEquiv R q s Y a) =
      strictLocalSectionFiberEquiv R q t Y a := by
  change strictLocalSectionFiberEquiv R q t Y
    ((strictLocalSectionFiberEquiv R q s Y).symm (strictLocalSectionFiberEquiv R q s Y a)) = _
  rw [Equiv.symm_apply_apply]

/-- A commuting action on the common strict local scheme makes the
specialization path equivariant for precomposition at the two points. -/
theorem strictLocalPath_equivariant {d : T ⟶ T} (hd : d ≫ q = q)
    {a : Spec (.of Ω) ≅ Spec (.of Ω)} {b : Spec (.of Ξ) ≅ Spec (.of Ξ)}
    (ha : a.hom ≫ s = s ≫ d) (hb : b.hom ≫ t = t ≫ d)
    (has : a.hom ≫ (s ≫ q) = s ≫ q) (hbt : b.hom ≫ (t ≫ q) = t ≫ q) :
    (pointPrecompositionAut (hs := hs) has).asIso.hom ≫
        (strictLocalPath R q s t hs ht).hom =
      (strictLocalPath R q s t hs ht).hom ≫ (pointPrecompositionAut (hs := ht) hbt).asIso.hom := by
  ext Y z
  obtain ⟨x, rfl⟩ := (strictLocalSectionFiberEquiv R q s Y).surjective z
  let dx : Over.mk q ⟶ Y.obj :=
    Over.homMk (d ≫ x.left) (by rw [Category.assoc, Over.w x]; exact hd)
  have he :
      (pointPrecompositionAut (hs := hs) has).asIso.hom.app Y
        (strictLocalSectionFiberEquiv R q s Y x) = strictLocalSectionFiberEquiv R q s Y dx := by
    apply Over.OverMorphism.ext
    rw [pointPrecompositionAut_app_left, strictLocalSectionFiberEquiv_apply_left,
      strictLocalSectionFiberEquiv_apply_left, ← Category.assoc, ha, Category.assoc]
    rfl
  change (strictLocalPath R q s t hs ht).hom.app Y
      ((pointPrecompositionAut (hs := hs) has).asIso.hom.app Y
        (strictLocalSectionFiberEquiv R q s Y x)) =
    (pointPrecompositionAut (hs := ht) hbt).asIso.hom.app Y
      ((strictLocalPath R q s t hs ht).hom.app Y (strictLocalSectionFiberEquiv R q s Y x))
  rw [he, strictLocalPath_hom_app_section, strictLocalPath_hom_app_section]
  apply Over.OverMorphism.ext
  rw [pointPrecompositionAut_app_left, strictLocalSectionFiberEquiv_apply_left,
    strictLocalSectionFiberEquiv_apply_left, ← Category.assoc, hb, Category.assoc]
  rfl

end Langlands.AlgebraicGeometry.FiniteEtale
