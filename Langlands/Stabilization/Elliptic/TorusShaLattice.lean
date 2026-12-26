import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Torus.SplitCoverCocycleVanishing
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingReduction
import Langlands.Stabilization.Elliptic.TorusShaDuality
import Langlands.Stabilization.Elliptic.KerOneFiniteLevel
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Cocharacters over a splitting field and over the algebraic closure -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaLattice

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme

set_option autoImplicit false

variable {F : Type} [Field F] (K : IntermediateField F (AlgebraicClosure F))
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)

/-- Extension of cocharacters from a splitting field `K ⊂ F̄` to `F̄`. -/
def latticeEquiv : TorusPointsTensorGalois.latticeRepresentation F K T ≃+ TorusLattice F T :=
  AddEquiv.ofBijective (cocharacterLattice.towerExtension F K (AlgebraicClosure F) T)
    (cocharacterLattice.towerExtension_bijective F K (AlgebraicClosure F) T hs)

theorem latticeEquiv_apply (x : TorusPointsTensorGalois.latticeRepresentation F K T) :
    latticeEquiv K T hs x = cocharacterLattice.towerExtension F K (AlgebraicClosure F) T x :=
  rfl

section Galois

variable [IsGalois F K]

/-- The extension of cocharacters is equivariant along restriction to `K`. -/
theorem latticeEquiv_galois (σ : Gal(AlgebraicClosure F/F))
    (x : TorusPointsTensorGalois.latticeRepresentation F K T) :
    latticeEquiv K T hs ((TorusPointsTensorGalois.latticeRepresentation F K T).ρ
        (KerOneFiniteLevel.res K σ) x) =
      cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T σ
        (latticeEquiv K T hs x) :=
  cocharacterLattice.towerExtension_galois F K (AlgebraicClosure F) T hs _ σ
    (fun y => (AlgEquiv.restrictNormal_commutes σ K y).symm) x

include hs in
/-- Automorphisms of `F̄` trivial on `K` act trivially on the cocharacters of a torus split
by `K`. -/
theorem res_ker_le :
    (KerOneFiniteLevel.res (F := F) K).ker ≤
      (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (latticeEquiv K T hs).surjective y
  rw [← latticeEquiv_galois, hσ, map_one]
  rfl

end Galois

section Natural

open StarActionFiniteStage

/-- The tower isomorphisms of base change are natural in the commutative group scheme. -/
theorem towerIsoOf_inv_naturality {B SL SK : Scheme.{0}} (bL : SL ⟶ B) (j : SK ⟶ SL)
    (bK : SK ⟶ B) (hc : j ≫ bL = bK) {T D : CommGroupScheme B} (p : T ⟶ D) :
    (CommGroupScheme.baseChange j).map ((CommGroupScheme.baseChange bL).map p) ≫
        (towerIsoOf bL j D bK hc).inv =
      (towerIsoOf bL j T bK hc).inv ≫ (CommGroupScheme.baseChange bK).map p := by
  subst hc
  simp only [towerIsoOf, eqToIso_refl, Iso.refl_trans]
  apply Additive.toMul.injective
  change (GroupScheme.baseChange j).map ((GroupScheme.baseChange bL).map
      (CommGroupScheme.groupHom p)) ≫ (baseChangeCompIso bL j D.toGrp).inv =
    (baseChangeCompIso bL j T.toGrp).inv ≫
      (GroupScheme.baseChange (j ≫ bL)).map (CommGroupScheme.groupHom p)
  rw [Iso.comp_inv_eq, Category.assoc, baseChangeCompIso_hom_naturality, Iso.inv_hom_id_assoc]

variable {D : CommGroupScheme (Spec (CommRingCat.of F))} (p : T ⟶ D)

/-- Extension of cocharacters from `K` to `F̄` commutes with postcomposition by a morphism of
tori. -/
theorem towerExtension_comp
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    cocharacterLattice.towerExtension F K (AlgebraicClosure F) D
        (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map p) =
      cocharacterLattice.towerExtension F K (AlgebraicClosure F) T ν ≫
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map p := by
  have h1 : ∀ {U : CommGroupScheme (Spec (CommRingCat.of F))}
      (μ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)),
      cocharacterLattice.towerExtension F K (AlgebraicClosure F) U μ =
        ((Gm.commBaseChangeIso (algebraBaseMap K (AlgebraicClosure F))).inv ≫
          (CommGroupScheme.baseChange (algebraBaseMap K (AlgebraicClosure F))).map μ) ≫
          (towerIsoOf (algebraBaseMap F K) (algebraBaseMap K (AlgebraicClosure F)) U
            (algebraBaseMap F (AlgebraicClosure F))
            (Lie.algebraBaseMap_tower (k := F) (K := K) (L := AlgebraicClosure F))).inv :=
    fun _ => rfl
  rw [h1, h1, Functor.map_comp]
  simp only [Category.assoc]
  rw [towerIsoOf_inv_naturality]

/-- Postcomposition of cocharacters over `E` with a morphism of tori. -/
def postcomp (E : Type) [Field E] [Algebra F E] :
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T) →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj D) :=
  AddMonoidHom.mk' (fun ν => ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F E)).map p)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)

/-- Postcomposition of cocharacters over `E` with a morphism of tori, as a morphism of
representations of `Gal(E/F)`. -/
def latticeMap (E : Type) [Field E] [Algebra F E] :
    TorusPointsTensorGalois.latticeRepresentation F E T ⟶
      TorusPointsTensorGalois.latticeRepresentation F E D :=
  Rep.ofHom ((((postcomp T p E).toIntLinearMap).restrictScalars
    (ULift.{0} ℤ)).intertwiningMap_of_isIntertwiningMap _ _
      (fun σ ν => (cocharacterLattice.galoisRepresentation_postcompose F E p σ ν).symm))

theorem latticeMap_apply (E : Type) [Field E] [Algebra F E]
    (ν : TorusPointsTensorGalois.latticeRepresentation F E T) :
    (latticeMap T p E).hom ν = ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F E)).map p :=
  rfl

/-- **Naturality of the extension of cocharacters** in the torus. -/
theorem latticeEquiv_latticeMap
    (hsD : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj D).toGrp)
    (ν : TorusPointsTensorGalois.latticeRepresentation F K T) :
    latticeEquiv K D hsD ((latticeMap T p K).hom ν) =
      latticeEquiv K T hs ν ≫
        (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map p :=
  towerExtension_comp K T p ν

end Natural

end Langlands.Stabilization.Elliptic.TorusShaLattice
