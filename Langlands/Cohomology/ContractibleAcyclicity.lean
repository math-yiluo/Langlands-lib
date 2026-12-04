import Langlands.Cohomology.IntervalResolution
import Langlands.Cohomology.AcyclicResolution.Lift
import Mathlib.Topology.Homotopy.Contractible

/-! # Locally constant sheaves on contractible spaces have no higher cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.IntervalProjection

open Langlands.Sheaf

variable {X Y Z : TopCat.{u}} {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
  [Module R M]

/-- The section of the cylinder at level `t`. -/
def level (X : TopCat.{u}) (t : unitInterval) : X ⟶ cyl X :=
  TopCat.ofHom ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩

section Lifts

variable {A : TopCat.Sheaf (ModuleCat.{u} R) X} {B : TopCat.Sheaf (ModuleCat.{u} R) Y}
  {C : TopCat.Sheaf (ModuleCat.{u} R) Z}

/-- The degree-zero augmentation of an injective resolution. -/
def augZero (I : InjectiveResolution B) : B ⟶ I.cocomplex.X 0 :=
  ((CochainComplex.fromSingle₀Equiv I.cocomplex B) I.ι).1

theorem augZero_comp_d (I : InjectiveResolution B) : augZero I ≫ I.cocomplex.d 0 1 = 0 :=
  ((CochainComplex.fromSingle₀Equiv I.cocomplex B) I.ι).2

theorem ι_f_zero (I : InjectiveResolution B) : I.ι.f 0 = augZero I := rfl

/-- The augmentation of the direct image of an injective resolution. -/
def pushAug (f : Y ⟶ X) (I : InjectiveResolution B) :
    (CochainComplex.single₀ _).obj ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj B) ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj
        I.cocomplex :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map (augZero I), by
      rw [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp, augZero_comp_d,
        Functor.map_zero]⟩

theorem pushAug_f_zero (f : Y ⟶ X) (I : InjectiveResolution B) :
    (pushAug f I).f 0 = (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map (augZero I) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

instance injective_pushforward_complex (f : Y ⟶ X) (I : InjectiveResolution B) (n : ℕ) :
    Injective ((((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj
      I.cocomplex).X n) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).injective_obj_of_injective (I.injective n)

/-- A cochain map from an injective resolution on `X` to the direct image of an injective
resolution on `Y`, lying over a coefficient map into the direct image. -/
def liftAlong (f : Y ⟶ X) (K : InjectiveResolution A) (I : InjectiveResolution B)
    (c : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj B) :
    K.cocomplex ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj
        I.cocomplex :=
  AcyclicResolution.lift K.ι c (pushAug f I)

theorem augZero_liftAlong (f : Y ⟶ X) (K : InjectiveResolution A) (I : InjectiveResolution B)
    (c : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj B) :
    augZero K ≫ (liftAlong f K I c).f 0 =
      c ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map (augZero I) := by
  have h := congrArg (fun χ => χ.f 0) (AcyclicResolution.comp_lift K.ι c (pushAug f I))
  simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero, pushAug_f_zero,
    ι_f_zero] at h
  exact h

/-- Composition of lifts lies over the composite coefficient map. -/
theorem augZero_comp_map (f : Y ⟶ X) (g : Z ⟶ Y) (K : InjectiveResolution A)
    (I : InjectiveResolution B) (I' : InjectiveResolution C)
    (c : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj B)
    (c' : B ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) g).obj C)
    (φ : K.cocomplex ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj I.cocomplex)
    (ψ : I.cocomplex ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) g).mapHomologicalComplex _).obj I'.cocomplex)
    (hφ : augZero K ≫ φ.f 0 =
      c ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map (augZero I))
    (hψ : augZero I ≫ ψ.f 0 =
      c' ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) g).map (augZero I')) :
    augZero K ≫
      (φ ≫ ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).map ψ).f 0 =
      (c ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map c') ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (g ≫ f)).map (augZero I') := by
  change augZero K ≫ φ.f 0 ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map (ψ.f 0) = _
  rw [reassoc_of% hφ, ← Functor.map_comp, hψ, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Two cochain maps out of an injective resolution agree after the augmentation if their
degree-zero components do. -/
theorem ι_comp_eq {K : InjectiveResolution A}
    {L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ}
    {φ ψ : K.cocomplex ⟶ L} (h : augZero K ≫ φ.f 0 = augZero K ≫ ψ.f 0) :
    K.ι ≫ φ = K.ι ≫ ψ :=
  HomologicalComplex.from_single_hom_ext h

end Lifts

section Cylinder

variable (R M)

theorem comapHom_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    LocallyConstantFunctions.comapHom R M f ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map
      (LocallyConstantFunctions.comapHom R M g) = LocallyConstantFunctions.comapHom R M (g ≫ f) :=
  rfl

theorem comapHom_id :
    LocallyConstantFunctions.comapHom R M (𝟙 X) = 𝟙 (LocallyConstantFunctions.sheaf X R M) :=
  rfl

theorem level_comp_proj (t : unitInterval) : level X t ≫ proj X = 𝟙 X := rfl

variable {R M}

theorem augZero_pushforwardResolution
    (J : InjectiveResolution (LocallyConstantFunctions.sheaf (cyl X) R M)) :
    augZero (pushforwardResolution J) = pushforwardAug J :=
  congrArg Subtype.val ((CochainComplex.fromSingle₀Equiv _ _).apply_symm_apply _)

/-- The lift of `J` along the level-`t` section, pushed down to the base, as an endomorphism
of the direct-image resolution. -/
def levelLiftDown (J : InjectiveResolution (LocallyConstantFunctions.sheaf (cyl X) R M))
    (t : unitInterval) :
    (pushforwardResolution J).cocomplex ⟶ (pushforwardResolution J).cocomplex :=
  let φ := ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)).mapHomologicalComplex _).map
    (liftAlong (level X t) J (pushforwardResolution J)
      (LocallyConstantFunctions.comapHom R M (level X t)))
  φ

/-- The lift of `J` along the level-`t` section, pushed down to the base, is homotopic to the
identity of the direct-image resolution. -/
def levelHomotopy (J : InjectiveResolution (LocallyConstantFunctions.sheaf (cyl X) R M))
    (t : unitInterval) :
    Homotopy (levelLiftDown J t) (𝟙 (pushforwardResolution J).cocomplex) := by
  refine AcyclicResolution.homotopyOfComp (pushforwardResolution J).ι _ _ (ι_comp_eq ?_)
  have hl := augZero_liftAlong (level X t) J (pushforwardResolution J)
    (LocallyConstantFunctions.comapHom R M (level X t))
  let P := TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)
  let Q := TopCat.Sheaf.pushforward (ModuleCat.{u} R) (level X t)
  let σ := liftAlong (level X t) J (pushforwardResolution J)
    (LocallyConstantFunctions.comapHom R M (level X t))
  let a := augZero (pushforwardResolution J)
  let cp := LocallyConstantFunctions.comapHom R M (proj X)
  let cl := LocallyConstantFunctions.comapHom R M (level X t)
  have e₁ : (cp ≫ P.map (augZero J)) ≫ P.map (σ.f 0) = cp ≫ P.map (augZero J ≫ σ.f 0) := by
    rw [Functor.map_comp]
    exact Category.assoc _ _ _
  have e₂ : cp ≫ P.map (augZero J ≫ σ.f 0) = cp ≫ P.map (cl ≫ Q.map a) := by
    rw [hl]
  have e₃ : cp ≫ P.map (cl ≫ Q.map a) = (cp ≫ P.map cl) ≫ P.map (Q.map a) := by
    rw [Functor.map_comp, Category.assoc]
  have e₄ : cp ≫ P.map cl = 𝟙 _ := rfl
  have e₅ : (cp ≫ P.map cl) ≫ P.map (Q.map a) = a := by
    rw [e₄]
    exact Category.id_comp _
  have hK : a = cp ≫ P.map (augZero J) := augZero_pushforwardResolution J
  change a ≫ P.map (σ.f 0) = a ≫ 𝟙 _
  rw [Category.comp_id]
  conv_lhs => rw [hK]
  exact e₁.trans (e₂.trans (e₃.trans e₅))

end Cylinder

section Endpoints

/-- Global sections of cochain complexes of module sheaves. -/
abbrev globalComplex (X : TopCat.{u}) (R : Type u) [CommRing R] :
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  (Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)).mapHomologicalComplex _

theorem homologyMap_eq_id_of_homotopy {K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ}
    {φ : K ⟶ K} (h : Homotopy φ (𝟙 K)) (q : ℕ) :
    HomologicalComplex.homologyMap ((globalComplex X R).map φ) q = 𝟙 _ := by
  rw [((Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)).mapHomotopy h
    ).homologyMap_eq, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

/-- A lift over the coefficient map of a continuous self-map equal to the identity acts as the
identity on the cohomology of global sections. -/
theorem homologyMap_of_eq_id (K : InjectiveResolution (LocallyConstantFunctions.sheaf X R M))
    (f : X ⟶ X) (hf : f = 𝟙 X)
    (χ : K.cocomplex ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj K.cocomplex)
    (hχ : augZero K ≫ χ.f 0 = LocallyConstantFunctions.comapHom R M f ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map (augZero K))
    (q : ℕ) :
    HomologicalComplex.homologyMap ((globalComplex X R).map χ) q = 𝟙 _ := by
  subst hf
  let χ' : K.cocomplex ⟶ K.cocomplex := χ
  have h : Homotopy χ' (𝟙 K.cocomplex) := by
    refine AcyclicResolution.homotopyOfComp K.ι _ _ (ι_comp_eq ?_)
    change augZero K ≫ χ.f 0 = augZero K ≫ 𝟙 _
    rw [hχ, Category.comp_id]
    exact Category.id_comp _
  exact homologyMap_eq_id_of_homotopy h q

end Endpoints

section Point

/-- The one-point space. -/
abbrev point : TopCat.{u} := TopCat.of PUnit.{u + 1}

/-- The map to the point. -/
def toPoint (X : TopCat.{u}) : X ⟶ point := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The point `x₀` as a map from the one-point space. -/
def fromPoint (x₀ : X) : point ⟶ X := TopCat.ofHom ⟨fun _ => x₀, continuous_const⟩

/-- On the one-point space, global sections preserve epimorphisms. -/
instance globalSections_point_preservesEpimorphisms :
    (Langlands.Sheaf.CompactSupport.globalSections (X := point.{u}) (R := R)
      ).PreservesEpimorphisms where
  preserves {F G} φ hφ := by
    rw [ModuleCat.epi_iff_surjective]
    have hl := (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} R) φ).2 hφ
    intro t
    obtain ⟨V, hV, ⟨s, hs⟩, hx⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff φ.hom).1 hl ⊤ t PUnit.unit trivial
    have hVtop : V = ⊤ := top_unique fun y _ => by cases y; exact hx
    subst hVtop
    refine ⟨s, hs.trans ?_⟩
    change G.obj.map (homOfLE _).op t = t
    rw [show (homOfLE (le_refl (⊤ : Opens point.{u}))).op = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl

instance globalSections_point_preservesHomology :
    (Langlands.Sheaf.CompactSupport.globalSections (X := point.{u}) (R := R)
      ).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Global sections of an injective resolution on the point are exact in positive degrees. -/
theorem isZero_homology_point {A : TopCat.Sheaf (ModuleCat.{u} R) point.{u}}
    (I : InjectiveResolution A) (q : ℕ) :
    IsZero (((globalComplex point.{u} R).obj I.cocomplex).homology (q + 1)) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  exact (HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (CochainComplex.prev_nat_succ q)
    (by simp only [CochainComplex.next]; rfl)).2
      ((I.exact_succ q).map (Langlands.Sheaf.CompactSupport.globalSections (X := point.{u})
        (R := R)))

end Point

section Constant

/-- Cohomology of global sections of a composite with a direct image. -/
theorem homologyMap_global_comp_pushforward (f : Y ⟶ X)
    {L₁ : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ}
    {L₂ L₃ : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Y) ℕ}
    (a : L₁ ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj L₂)
    (b : L₂ ⟶ L₃) (n : ℕ) :
    HomologicalComplex.homologyMap ((globalComplex X R).map
      (a ≫ ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).map b)) n =
      HomologicalComplex.homologyMap ((globalComplex X R).map a) n ≫
        HomologicalComplex.homologyMap ((globalComplex Y R).map b) n := by
  rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- A lift over the coefficient map of a constant self-map kills cohomology of global sections
in positive degrees: it factors through the one-point space. -/
theorem homologyMap_of_eq_const (K : InjectiveResolution (LocallyConstantFunctions.sheaf X R M))
    (x₀ : X) (f : X ⟶ X) (hf : f = toPoint X ≫ fromPoint x₀)
    (χ : K.cocomplex ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).mapHomologicalComplex _).obj K.cocomplex)
    (hχ : augZero K ≫ χ.f 0 = LocallyConstantFunctions.comapHom R M f ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map (augZero K))
    (q : ℕ) :
    HomologicalComplex.homologyMap ((globalComplex X R).map χ) (q + 1) = 0 := by
  subst hf
  let I := injectiveResolution (LocallyConstantFunctions.sheaf point.{u} R M)
  let l₁ := liftAlong (fromPoint x₀) K I (LocallyConstantFunctions.comapHom R M (fromPoint x₀))
  let l₂ := liftAlong (toPoint X) I K (LocallyConstantFunctions.comapHom R M (toPoint X))
  let χ' := l₁ ≫ ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) (fromPoint x₀)
    ).mapHomologicalComplex _).map l₂
  have hχ' := augZero_comp_map (fromPoint x₀) (toPoint X) K I K
    (LocallyConstantFunctions.comapHom R M (fromPoint x₀))
    (LocallyConstantFunctions.comapHom R M (toPoint X)) l₁ l₂
    (augZero_liftAlong _ _ _ _) (augZero_liftAlong _ _ _ _)
  have h : Homotopy χ χ' :=
    AcyclicResolution.homotopyOfComp K.ι _ _ (ι_comp_eq (hχ.trans hχ'.symm))
  have hZ : IsZero (((globalComplex X R).obj (((TopCat.Sheaf.pushforward (ModuleCat.{u} R)
      (fromPoint x₀)).mapHomologicalComplex _).obj I.cocomplex)).homology (q + 1)) :=
    isZero_homology_point I q
  rw [((Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)).mapHomotopy h
    ).homologyMap_eq]
  change HomologicalComplex.homologyMap ((globalComplex X R).map l₁ ≫ (globalComplex X R).map
    (((TopCat.Sheaf.pushforward (ModuleCat.{u} R) (fromPoint x₀)).mapHomologicalComplex _).map
      l₂)) (q + 1) = 0
  rw [HomologicalComplex.homologyMap_comp, hZ.eq_of_tgt (HomologicalComplex.homologyMap _ _) 0,
    zero_comp]

end Constant

end Langlands.Cohomology.IntervalProjection

namespace Langlands.Cohomology.TopologicalDerivedSections

open IntervalProjection Langlands.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- **Contractible spaces.** The sheaf of locally constant functions with values in a module
has no ordinary cohomology in positive degrees on a contractible space. -/
theorem isZero_ordinaryCohomology_of_contractible [ContractibleSpace X] (q : ℕ) :
    IsZero ((ordinaryCohomology X R (q + 1)).obj
      (LocallyConstantFunctions.sheaf X R M)) := by
  obtain ⟨x₀, ⟨F⟩⟩ := _root_.id_nullhomotopic X
  let H : cyl X ⟶ X := TopCat.ofHom ⟨fun z => F (z.2, z.1), F.continuous.comp continuous_swap⟩
  have h₀ : level X 0 ≫ H = 𝟙 X := by
    ext x
    exact F.apply_zero x
  have h₁ : level X 1 ≫ H = toPoint X ≫ fromPoint x₀ := by
    ext x
    exact F.apply_one x
  let J := injectiveResolution (LocallyConstantFunctions.sheaf (cyl X) R M)
  let K := pushforwardResolution J
  let θ := liftAlong H K J (LocallyConstantFunctions.comapHom R M H)
  let σ (t : unitInterval) := liftAlong (level X t) J K
    (LocallyConstantFunctions.comapHom R M (level X t))
  let χ (t : unitInterval) := θ ≫ ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) H
    ).mapHomologicalComplex _).map (σ t)
  have hχ (t : unitInterval) := augZero_comp_map H (level X t) K J K
    (LocallyConstantFunctions.comapHom R M H)
    (LocallyConstantFunctions.comapHom R M (level X t)) θ (σ t)
    (augZero_liftAlong _ _ _ _) (augZero_liftAlong _ _ _ _)
  have hσ (t : unitInterval) (n : ℕ) :
      HomologicalComplex.homologyMap ((globalComplex (cyl X) R).map (σ t)) n = 𝟙 _ :=
    homologyMap_eq_id_of_homotopy (levelHomotopy J t) n
  have hsplit (t : unitInterval) (n : ℕ) :
      HomologicalComplex.homologyMap ((globalComplex X R).map (χ t)) n =
        HomologicalComplex.homologyMap ((globalComplex X R).map θ) n := by
    rw [homologyMap_global_comp_pushforward H θ (σ t) n, hσ]
    exact Category.comp_id _
  have e₀ := homologyMap_of_eq_id K (level X 0 ≫ H) h₀ (χ 0) (hχ 0) (q + 1)
  have e₁ := homologyMap_of_eq_const K x₀ (level X 1 ≫ H) h₁ (χ 1) (hχ 1) q
  have e₀' := (hsplit 0 (q + 1)).symm.trans e₀
  have e₁' := (hsplit 1 (q + 1)).symm.trans e₁
  have hK : IsZero (((globalComplex X R).obj K.cocomplex).homology (q + 1)) := by
    rw [IsZero.iff_id_eq_zero]
    exact e₀'.symm.trans e₁'
  exact hK.of_iso (K.isoRightDerivedObj _ (q + 1))


end Langlands.Cohomology.TopologicalDerivedSections
