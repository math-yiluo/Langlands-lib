import Langlands.AlgebraicGeometry.CondensedQbarGalois
import Langlands.AlgebraicGeometry.CondensedQbarPairingProof
import Langlands.AlgebraicGeometry.CondensedQbarSpecializationProof
import Langlands.AlgebraicGeometry.ProEtaleGeometricSpecializationProof

/-! # Galois transport and fixed vectors from sections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse

namespace Langlands.AlgebraicGeometry

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {s t x : X}

/-- Successive transport of germs composes contravariantly in site points. -/
theorem TransportsGeometricGerms.comp
    {f : residueProEtalePoint X s ⟶ residueProEtalePoint X t}
    {g : residueProEtalePoint X t ⟶ residueProEtalePoint X x}
    {α : fiber ℓ X t ⟶ fiber ℓ X s} {β : fiber ℓ X x ⟶ fiber ℓ X t}
    (hf : TransportsGeometricGerms ℓ X s t f α) (hg : TransportsGeometricGerms ℓ X t x g β) :
    TransportsGeometricGerms ℓ X s x (f ≫ g) (β ≫ α) := by
  intro M U a
  rw [NatTrans.comp_app, Functor.map_comp, ← Category.assoc, hg, hf]
  rfl

namespace FiberGalois

private theorem point_one (X : Scheme.{u}) (x : X) : residueGaloisPointMap X x 1 = 𝟙 _ := by
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  rintro ⟨a⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of (AlgebraicClosure (X.residueField x)))) ≫ a.left = a.left
  rw [Spec.map_id, Category.id_comp]

/-- On lifts the point map for `g * h` first applies `h`, then `g`. -/
private theorem point_mul (g h : ResidueGalois X x) :
    residueGaloisPointMap X x (g * h) = residueGaloisPointMap X x g ≫
      residueGaloisPointMap X x h := by
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  rintro ⟨a⟩
  apply ULift.ext
  apply Over.OverMorphism.ext
  let G := CommRingCat.ofHom g.toRingEquiv.toRingHom
  let H := CommRingCat.ofHom h.toRingEquiv.toRingHom
  change Spec.map (H ≫ G) ≫ a.left = Spec.map G ≫ Spec.map H ≫ a.left
  rw [Spec.map_comp_assoc]

/-- A lift obtained by evaluating a section factors through the geometric point over `X`. -/
private theorem point_fixed {f : residueProEtalePoint X s ⟶ residueProEtalePoint X t}
    (hf : IsSectionSpecialization X s t f) (g : ResidueGalois X s) :
    residueGaloisPointMap X s g ≫ f = f := by
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨l, _, _, hl⟩ := hf U a
  apply ULift.ext
  apply Over.OverMorphism.ext
  let G := CommRingCat.ofHom g.toRingEquiv.toRingHom
  have hg : Spec.map G ≫ geometricPoint X s = geometricPoint X s := by
    let i := CommRingCat.ofHom (algebraMap (X.residueField s) (AlgebraicClosure (X.residueField s)))
    have hi : i ≫ G = i := by ext r; exact g.commutes r
    unfold geometricPoint
    rw [← Spec.map_comp_assoc, hi]
  change Spec.map G ≫ (f.hom.app U a).down.left = (f.hom.app U a).down.left
  rw [← hl]
  exact (Category.assoc (Spec.map G) (geometricPoint X s) l).symm.trans
    (congrArg (· ≫ l) hg)

/-- A geometric closed lift admits a unique extension to a section, giving specialization. -/
theorem section_specialization (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    (s t : Spec (.of R)) (ht : t = closedPoint R) :
    ∃ f : residueProEtalePoint (Spec (.of R)) s ⟶ residueProEtalePoint (Spec (.of R)) t,
      IsSectionSpecialization (Spec (.of R)) s t f := by
  let X := Spec (.of R)
  let c := geometricPoint X t
  have hc : c (closedPoint (AlgebraicClosure (X.residueField t))) = closedPoint R :=
    (Scheme.fromSpecResidueField_apply t _).trans ht
  have lifts (U : X.ProEt) (a : Over.mk c ⟶ (Scheme.ProEt.forget X).obj U) :
      ∃ l : X ⟶ U.left, l ≫ U.hom = 𝟙 X ∧ c ≫ l = a.left := by
    apply ProEtaleSpecialization.extend c hc U.hom (𝟙 X)
    exact (Over.w a).trans (Category.comp_id c).symm
  choose l hl hcl using lifts
  let y (U : X.ProEt) (a : Over.mk c ⟶ (Scheme.ProEt.forget X).obj U) :
      Over.mk (geometricPoint X s) ⟶ (Scheme.ProEt.forget X).obj U :=
    Over.homMk (geometricPoint X s ≫ l U a) (by
      change (geometricPoint X s ≫ l U a) ≫ U.hom = geometricPoint X s
      rw [Category.assoc, hl, Category.comp_id])
  refine ⟨⟨⟨fun U => ↾fun z => ULift.up (y U z.down), ?_⟩⟩, ?_⟩
  · intro U V f
    apply ConcreteCategory.hom_ext
    rintro ⟨a⟩
    let a' := a ≫ (Scheme.ProEt.forget X).map f
    have hn : l V a' = l U a ≫ f.left := by
      apply ProEtaleSpecialization.extend_unique c hc V.hom
      · have hf : f.left ≫ V.hom = U.hom := MorphismProperty.Over.w f
        rw [Category.assoc, hf, hl, hl]
      · rw [hcl, ← Category.assoc, hcl]
        rfl
    apply ULift.ext
    apply Over.OverMorphism.ext
    change geometricPoint X s ≫ l V a' = (geometricPoint X s ≫ l U a) ≫ f.left
    rw [hn, Category.assoc]
  · exact fun U a => ⟨l U a.down, hl U a.down, hcl U a.down, rfl⟩

variable [TopologicalSpace.NoetherianSpace X]

private theorem representation (ℓ : ℕ) [Fact ℓ.Prime] (x : X) (M : Modules ℓ X) :
    ∃! ρ, IsCondensedQbarGaloisAction ℓ X x M ρ := by
  have hex (g : ResidueGalois X x) := (condensedQbarSpecialization ℓ X).2.1 x x
    (residueGaloisPointMap X x g)
  choose α hα using fun g => (hex g).exists
  have h1 : α 1 = 𝟙 _ := by
    apply (hex 1).unique (hα 1)
    rw [point_one]
    intro M U a
    rw [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hmul (g h : ResidueGalois X x) : α (g * h) = α h ≫ α g := by
    apply (hex (g * h)).unique (hα _)
    rw [point_mul]
    exact (hα g).comp (hα h)
  let ρ : Representation (PadicAlgCl ℓ) (ResidueGalois X x) ((fiber ℓ X x).obj M) :=
    { toFun := fun g => ((α g).app M).hom
      map_one' := by rw [h1]; rfl
      map_mul' := fun g h => by rw [hmul]; rfl }
  refine ⟨ρ, fun g => ⟨α g, hα g, rfl⟩, ?_⟩
  intro τ hτ
  apply MonoidHom.ext
  intro g
  obtain ⟨β, hβ, e⟩ := hτ g
  rw [e, (hex g).unique hβ (hα g)]
  rfl

private theorem naturality {M N : Modules ℓ X} (a : M ⟶ N) {ρ τ}
    (hρ : IsCondensedQbarGaloisAction ℓ X x M ρ) (hτ : IsCondensedQbarGaloisAction ℓ X x N τ)
    (g : ResidueGalois X x) (v : (fiber ℓ X x).obj M) :
    (fiber ℓ X x).map a (ρ g v) = τ g ((fiber ℓ X x).map a v) := by
  obtain ⟨α, hα, e⟩ := hρ g
  obtain ⟨β, hβ, e'⟩ := hτ g
  have heq := ((condensedQbarSpecialization ℓ X).2.1 x x _).unique hβ hα
  rw [e, e', heq]
  exact ConcreteCategory.congr_hom (α.naturality a).symm v

private theorem fixed {f : residueProEtalePoint X s ⟶ residueProEtalePoint X t}
    (hf : IsSectionSpecialization X s t f) {α : fiber ℓ X t ⟶ fiber ℓ X s}
    (hα : TransportsGeometricGerms ℓ X s t f α) {M : Modules ℓ X} {ρ}
    (hρ : IsCondensedQbarGaloisAction ℓ X s M ρ) (g : ResidueGalois X s)
    (v : (fiber ℓ X t).obj M) : ρ g (α.app M v) = α.app M v := by
  obtain ⟨β, hβ, e⟩ := hρ g
  have ht := hβ.comp hα
  rw [point_fixed hf] at ht
  have heq := ((condensedQbarSpecialization ℓ X).2.1 s t f).unique ht hα
  rw [e]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app heq M) v

/-- The residue Galois group fixes the image of specialization by sections pointwise. -/
theorem specialize (ℓ : ℕ) [Fact ℓ.Prime] (s t : X)
    (h : ∃ f, IsSectionSpecialization X s t f) :
    ∃ (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), IsSectionSpecialization X s t f ∧
        TransportsGeometricGerms ℓ X s t f α ∧
        ∀ (M : Modules ℓ X) ρ, IsCondensedQbarGaloisAction ℓ X s M ρ →
          ∀ g v, ρ g (α.app M v) = α.app M v := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨α, hα, _⟩ := (condensedQbarSpecialization ℓ X).2.1 s t f
  exact ⟨f, α, hf, hα, fun _ _ => fixed hf hα⟩

end FiberGalois

/-- The Galois representation, its compatibilities and fixed specialization images. -/
theorem condensedQbarGalois : CondensedQbarGaloisStatement.{u} := by
  intro ℓ _
  constructor
  · intro X _ x
    refine ⟨FiberGalois.representation ℓ x, fun _ _ a _ _ => FiberGalois.naturality a, ?_⟩
    intro M b hb B ρ hB hρ g
    obtain ⟨α, hα, he⟩ := hρ g
    rw [he]
    exact (condensedQbarPairing ℓ X M b hb).2.2 x x _ α hα B B hB hB
  · intro R _ _ _ s X t
    exact FiberGalois.specialize ℓ (X := X) s t (FiberGalois.section_specialization R s t rfl)

end Langlands.AlgebraicGeometry
