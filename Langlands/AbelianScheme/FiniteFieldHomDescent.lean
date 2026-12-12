import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup

/-! # Descent of abelian homomorphisms to finite fields -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

namespace Langlands.AbelianScheme

local notation "baseMap" K:max L:max => Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {S T U : Scheme.{u}}

private def baseChangeCompIsoOfEq (b : T ⟶ S) (c : U ⟶ T) {d : U ⟶ S}
    (h : c ≫ b = d) (A : AbelianScheme S) :
    (baseChange d).obj A ≅ (baseChange c).obj ((baseChange b).obj A) :=
  h ▸ baseChangeCompIso b c A

private theorem baseChangeCompIsoOfEq_naturality (b : T ⟶ S) (c : U ⟶ T) {d : U ⟶ S}
    (h : c ≫ b = d) {A B : AbelianScheme S} (f : A ⟶ B) :
    (baseChange d).map f ≫ (baseChangeCompIsoOfEq b c h B).hom =
      (baseChangeCompIsoOfEq b c h A).hom ≫ (baseChange c).map ((baseChange b).map f) := by
  subst d
  exact (baseChangeCompNatIso b c).hom.naturality f

private theorem baseChangeCompIsoOfEq_fst (b : T ⟶ S) (c : U ⟶ T) {d : U ⟶ S}
    (h : c ≫ b = d) (A : AbelianScheme S) :
    hom (baseChangeCompIsoOfEq b c h A).hom ≫ pullback.fst ((baseChange b).obj A).X.hom c ≫
      pullback.fst A.X.hom b = pullback.fst A.X.hom d := by
  subst d
  exact ConnectedEtaleRationalHomDescent.hom_baseChangeCompIso_hom_fst b c A

private theorem baseChangeCompIsoOfEq_snd (b : T ⟶ S) (c : U ⟶ T) {d : U ⟶ S}
    (h : c ≫ b = d) (A : AbelianScheme S) :
    (hom (baseChangeCompIsoOfEq b c h A).hom ≫ pullback.fst ((baseChange b).obj A).X.hom c) ≫
        pullback.snd A.X.hom b = pullback.snd A.X.hom d ≫ c := by
  let A₀ := (baseChange b).obj A
  let e := baseChangeCompIsoOfEq b c h A
  change (hom e.hom ≫ pullback.fst A₀.X.hom c) ≫ A₀.X.hom = _
  calc
    _ = hom e.hom ≫ (pullback.fst A₀.X.hom c ≫ A₀.X.hom) := Category.assoc _ _ _
    _ = hom e.hom ≫ (pullback.snd A₀.X.hom c ≫ c) :=
      congrArg (fun z => hom e.hom ≫ z) pullback.condition
    _ = (hom e.hom ≫ pullback.snd A₀.X.hom c) ≫ c := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun z => z ≫ c) (Over.w (groupHom e.hom).hom.hom)

private theorem lifts_abelianHom_over (c : T ⟶ S) [(Over.pullback c).Faithful]
    {A B : AbelianScheme T} {A₀ B₀ : AbelianScheme S}
    (eA : A ≅ (baseChange c).obj A₀) (eB : B ≅ (baseChange c).obj B₀)
    (f : A ⟶ B) (g : A₀.X ⟶ B₀.X)
    (hcompare : (hom eA.hom ≫ pullback.fst A₀.X.hom c) ≫ g.left =
      hom f ≫ (hom eB.hom ≫ pullback.fst B₀.X.hom c)) :
    ∃ (f₀ : A₀ ⟶ B₀), eA.hom ≫ (baseChange c).map f₀ = f ≫ eB.hom := by
  let P := Over.pullback c
  let uA := (groupHom eA.hom).hom.hom
  let uB := (groupHom eB.hom).hom.hom
  let fOver := (groupHom f).hom.hom
  have hπ : (P.map g).left ≫ pullback.fst B₀.X.hom c =
      pullback.fst A₀.X.hom c ≫ g.left := by
    change ((Over.pullback c).map g).left ≫ _ = _
    simp only [Over.pullback_map_left, pullback.lift_fst]
  have hmap : uA ≫ P.map g = fOver ≫ uB := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (hom eA.hom ≫ (P.map g).left) ≫ pullback.fst B₀.X.hom c =
        (hom f ≫ hom eB.hom) ≫ pullback.fst B₀.X.hom c
      rw [Category.assoc, hπ, Category.assoc, ← Category.assoc (hom eA.hom)]
      exact hcompare
    · exact (Over.w (uA ≫ P.map g)).trans (Over.w (fOver ≫ uB)).symm
  let vA := (groupHom eA.inv).hom.hom
  have hInv : vA ≫ uA = 𝟙 _ :=
    congrArg (fun a => (groupHom a).hom.hom) eA.inv_hom_id
  have hEq : P.map g = vA ≫ fOver ≫ uB := by
    have h := congrArg (fun a => vA ≫ a) hmap
    rwa [← Category.assoc vA uA, hInv, Category.id_comp] at h
  have : IsMonHom (P.map g) := by
    rw [hEq]
    infer_instance
  let := GroupScheme.GaloisCocharacterDescent.isMonHom_of_faithfulMap P g
  refine ⟨Additive.ofMul (Grp.homMk g), ?_⟩
  apply Additive.toMul.injective
  apply Grp.hom_ext
  exact hmap

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

private theorem intermediateBaseMap_comp (L : IntermediateField F k) :
    baseMap L k ≫ baseMap F L = baseMap F k := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq F L k]

/-- Direct and successive base change through an intermediate field are canonically isomorphic. -/
def intermediateFieldBaseChangeIso (L : IntermediateField F k)
    (A : AbelianScheme (Spec (CommRingCat.of F))) :
    (baseChange (baseMap F k)).obj A ≅ (baseChange (baseMap L k)).obj
      ((baseChange (baseMap F L)).obj A) :=
  baseChangeCompIsoOfEq (baseMap F L) (baseMap L k) (intermediateBaseMap_comp L) A

theorem intermediateFieldBaseChangeIso_naturality
    (L : IntermediateField F k) {A B : AbelianScheme (Spec (.of F))} (f : A ⟶ B) :
    (baseChange (baseMap F k)).map f ≫ (intermediateFieldBaseChangeIso L B).hom =
      (intermediateFieldBaseChangeIso L A).hom ≫
        (baseChange (baseMap L k)).map ((baseChange (baseMap F L)).map f) :=
  baseChangeCompIsoOfEq_naturality (baseMap F L) (baseMap L k) (intermediateBaseMap_comp L) f

private def intermediateFieldProjection (L : IntermediateField F k)
    (A : AbelianScheme (Spec (CommRingCat.of F))) :
    ((baseChange (baseMap F k)).obj A).X.left ⟶ ((baseChange (baseMap F L)).obj A).X.left :=
  hom (intermediateFieldBaseChangeIso L A).hom ≫
    pullback.fst ((baseChange (baseMap F L)).obj A).X.hom (baseMap L k)

private theorem intermediateFieldProjection_fst (L : IntermediateField F k)
    (A : AbelianScheme (Spec (CommRingCat.of F))) :
    intermediateFieldProjection L A ≫ pullback.fst A.X.hom (baseMap F L) =
      pullback.fst A.X.hom (baseMap F k) :=
  (Category.assoc _ _ _).trans
    (baseChangeCompIsoOfEq_fst (baseMap F L) (baseMap L k) (intermediateBaseMap_comp L) A)

private theorem intermediateFieldProjection_snd (L : IntermediateField F k)
    (A : AbelianScheme (Spec (CommRingCat.of F))) :
    intermediateFieldProjection L A ≫ pullback.snd A.X.hom (baseMap F L) =
      pullback.snd A.X.hom (baseMap F k) ≫ baseMap L k :=
  baseChangeCompIsoOfEq_snd (baseMap F L) (baseMap L k) (intermediateBaseMap_comp L) A

/-- Descent of a homomorphism between the base changes of two abelian schemes to a
finite intermediate field containing a specified set. -/
def HasFiniteFieldHomModel {A B : AbelianScheme (Spec (CommRingCat.of F))}
    (f : (baseChange (baseMap F k)).obj A ⟶ (baseChange (baseMap F k)).obj B)
    (s : Finset k) : Prop :=
  ∃ (L : IntermediateField F k), Finite L ∧ (s : Set k) ⊆ L ∧
    ∃ (f₀ : (baseChange (baseMap F L)).obj A ⟶ (baseChange (baseMap F L)).obj B),
      (intermediateFieldBaseChangeIso L A).hom ≫ (baseChange (baseMap L k)).map f₀ =
        f ≫ (intermediateFieldBaseChangeIso L B).hom

theorem exists_finiteFieldHomModel [Finite F] [Algebra.IsAlgebraic F k]
    {A B : AbelianScheme (Spec (CommRingCat.of F))}
    (f : (baseChange (baseMap F k)).obj A ⟶ (baseChange (baseMap F k)).obj B)
    (s : Finset k) : HasFiniteFieldHomModel f s := by
  let d := baseMap F k
  have hf : hom f ≫ pullback.snd B.X.hom d = pullback.snd A.X.hom d :=
    Over.w (groupHom f).hom.hom
  obtain ⟨R, hR, hs, g, hg, hcompare⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      A.X.hom B.X.hom (hom f) hf s
  let L : IntermediateField F k :=
    (show R.IsAlgebraic from fun x _ => Algebra.IsAlgebraic.isAlgebraic x).toIntermediateField
  have : Algebra.IsIntegral F L := inferInstance
  have : Algebra.FiniteType F L := (Subalgebra.fg_iff_finiteType R).mp hR
  have : Module.Finite F L := Algebra.IsIntegral.finite
  have hq : intermediateFieldProjection L A ≫ g =
      hom f ≫ intermediateFieldProjection L B :=
    hcompare (intermediateFieldProjection L A) (intermediateFieldProjection L B)
      (intermediateFieldProjection_fst L A) (intermediateFieldProjection_snd L A)
      (intermediateFieldProjection_fst L B) (intermediateFieldProjection_snd L B)
  let := GroupScheme.GaloisCocharacterDescent.faithful_algebraPullback L k
  exact ⟨L, Module.finite_of_finite F, hs, lifts_abelianHom_over (baseMap L k)
    (intermediateFieldBaseChangeIso L A) (intermediateFieldBaseChangeIso L B) f
    (Over.homMk g hg) hq⟩

end Langlands.AbelianScheme
