import Langlands.GroupScheme.Torus.AdditiveInvariant.Realization
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeFinite
import Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped MonoidAlgebra CategoryTheory.MonObj
namespace Langlands.TorusInvariant

variable {F L E : Type u} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
  {Z T U : Tori F}

abbrev Splits (L : Type u) [Field L] [Algebra F L] (T : Tori F) :=
  IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp

/-- A common finite Galois splitting field inside the chosen algebraic closure. -/
lemma common [CharZero F] (hZ : IsTorus Z.toGrp) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ IsGalois F K ∧
      Splits K Z ∧ Splits K T ∧ Splits K U := by
  let d := hZ.commonFiniteGaloisSplitting hT
  let K := d.carrier
  have hZK := d.split_left
  have hTK := d.split_right
  obtain ⟨M,_,_,_,_,hUM⟩ := torusFiniteGaloisSplitting K _
    (IsTorus.baseChange_of_isAlgebraic F K U.toGrp hU)
  let : Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional F M := FiniteDimensional.trans F K M
  have hZM := hZK.baseChange_fieldTower F K M Z.toGrp
  have hTM := hTK.baseChange_fieldTower F K M T.toGrp
  have hUM' := (IsSplitTorus.baseChange_fieldTower_iff F K M U.toGrp).2 hUM
  let j : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra M (AlgebraicClosure F) := j.toRingHom.toAlgebra
  let : IsScalarTower F M (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let D := IntermediateField.normalClosure F M (AlgebraicClosure F)
  exact ⟨D, inferInstance, inferInstance, hZM.baseChange_fieldTower F M D Z.toGrp,
    hTM.baseChange_fieldTower F M D T.toGrp, hUM'.baseChange_fieldTower F M D U.toGrp⟩

abbrev pull (L : Type u) [Field L] [Algebra F L] (g : Z.toGrp ⟶ T.toGrp) : Ch L T →+ Ch L Z :=
  characterLattice.comapHom (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj Z)
    (Q := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F L)).map g)

lemma finite_coker (g : Z.toGrp ⟶ T.toGrp) (hg : IsFinite (kernel g).X.hom)
    (hZ : Splits L Z) (hT : Splits L T) : Finite (Ch L Z ⧸ (pull L g).range) := by
  let f := (GroupScheme.baseChange (algebraBaseMap F L)).map g
  have hf : IsFinite (kernel f).X.hom := HomIsogeny.finite_kernel_baseChange (algebraBaseMap F L) g
  let a := Diagonalizable.homKernelDiagonalizableIso f hZ hT
  let e := (Grp.forget _).mapIso a
  have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
  have hinv : IsFinite e.inv.left := inferInstance
  have : IsFinite (Diagonalizable.groupScheme (CommRingCat.of L) (Ch L Z ⧸ (pull L g).range)).X.hom := by
    have he : e.inv.left ≫ (kernel f).X.hom =
        (Diagonalizable.groupScheme (CommRingCat.of L) (Ch L Z ⧸ (pull L g).range)).X.hom := e.inv.w
    rw [← he]
    exact MorphismProperty.comp_mem @IsFinite _ _ hinv hf
  exact RelativeMultiplicativeType.finite_characters_of_isFinite (CommRingCat.of L) _

/-- Use the integral Galois action on the actual character group. -/
def canonical (hT : Splits L T) : Model F L (characterLattice.galoisRepresentation F L T).asModule where
  T := T
  split := hT
  e := (characterLattice.galoisRepresentation F L T).asModuleEquiv.toAddEquiv
  act σ m := by
    let ρ := characterLattice.galoisRepresentation F L T
    apply ρ.asModuleEquiv.symm.injective
    exact (ρ.asModuleEquiv_symm_map_rho σ (ρ.asModuleEquiv m)).symm

lemma over_splitting_field [FiniteDimensional F L] [IsGalois F L]
    {V : Type u} [AddCommGroup V] [Module ℚ V] {w : Tori F → V} (hw : OnTori w)
    (g : Z.toGrp ⟶ T.toGrp) (hg : IsFinite (kernel g).X.hom)
    (hZ : Splits L Z) (hT : Splits L T) (hU : Splits L U) (i : Ch L U →+ Ch L T)
    (hi : Function.Injective i) (he : Function.Exact i (pull L g))
    (ha : ∀ σ χ, i (characterLattice.galoisRepresentation F L U σ χ) =
      characterLattice.galoisRepresentation F L T σ (i χ)) : w T = w Z + w U := by
  let ρ := characterLattice.galoisRepresentation F L
  let i' := integralMap (ρ U) (ρ T) i ha
  let p := integralMap (ρ T) (ρ Z) (pull L g) fun σ χ =>
    (characterLattice.galoisRepresentation_naturality F L (_root_.Additive.ofMul g : Z ⟶ T) σ χ).symm
  exact hw.finite_cokernel (canonical hU) (canonical hT) (canonical hZ) i' p hi he
    (finite_coker g hg hZ hT)

variable [Algebra L E] [IsScalarTower F L E]

/-- Extension of characters from a splitting field to a larger field. -/
def transfer (E : Type u) [Field E] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
    (hT : Splits L T) : Ch L T ≃+ Ch E T :=
  (characterLattice.baseChangeEquiv (algebraBaseMap L E) _ hT).trans
    (characterTowerEquiv F L E T).symm.toAddEquiv

lemma transfer_pull (g : Z.toGrp ⟶ T.toGrp) (hZ : Splits L Z) (hT : Splits L T) (χ : Ch L T) :
    transfer E hZ (pull L g χ) = pull E g (transfer E hT χ) := by
  let a : Z ⟶ T := _root_.Additive.ofMul g
  let c (K : Type u) [Field K] [Algebra F K] := CommGroupScheme.baseChange (algebraBaseMap F K)
  apply (characterTowerEquiv F L E Z).injective
  change (characterTowerEquiv F L E Z) ((characterTowerEquiv F L E Z).symm
    (characterLattice.baseChange (algebraBaseMap L E) _ ((c L).map a ≫ χ))) =
    (characterTowerEquiv F L E Z) ((c E).map a ≫ (characterTowerEquiv F L E T).symm
      (characterLattice.baseChange (algebraBaseMap L E) _ χ))
  dsimp only [c]
  rw [LinearEquiv.apply_symm_apply, characterLattice.baseChange_precomp,
    characterTowerEquiv_comp, LinearEquiv.apply_symm_apply]

lemma transfer_act [Normal F L] (hT : Splits L T) (σ : Gal(E/F)) (χ : Ch L T) :
    transfer E hT (characterLattice.galoisRepresentation F L T (σ.restrictNormal L) χ) =
      characterLattice.galoisRepresentation F E T σ (transfer E hT χ) :=
  characterLattice.towerExtension_restrictNormal (T := T) σ χ

/-- Transport the given exactness and equivariance down to a finite splitting field. -/
lemma over_extension [FiniteDimensional F L] [IsGalois F L] [Normal F E]
    {V : Type u} [AddCommGroup V] [Module ℚ V] {w : Tori F → V} (hw : OnTori w)
    (g : Z.toGrp ⟶ T.toGrp) (hg : IsFinite (kernel g).X.hom)
    (hZ : Splits L Z) (hT : Splits L T) (hU : Splits L U) (e : Ch E U →+ Ch E T)
    (hi : Function.Injective e) (he : e.range = (pull E g).ker)
    (ha : ∀ σ χ, e (characterLattice.galoisRepresentation F E U σ χ) =
      characterLattice.galoisRepresentation F E T σ (e χ)) : w T = w Z + w U := by
  let i := (transfer E hT).symm.toAddMonoidHom.comp (e.comp (transfer E hU).toAddMonoidHom)
  have comm (χ : Ch L U) : transfer E hT (i χ) = e (transfer E hU χ) :=
    (transfer E hT).apply_symm_apply _
  refine over_splitting_field hw g hg hZ hT hU i
    ((transfer E hT).symm.injective.comp (hi.comp (transfer E hU).injective)) ?_ ?_
  · intro χ
    rw [← map_eq_zero_iff (transfer E hZ) (transfer E hZ).injective, transfer_pull g hZ hT,
      ← AddMonoidHom.mem_ker, ← he]
    constructor
    · rintro ⟨ψ,hψ⟩
      obtain ⟨ψ,rfl⟩ := (transfer E hU).surjective ψ
      exact ⟨ψ, (transfer E hT).injective ((comm ψ).trans hψ)⟩
    · rintro ⟨ψ,rfl⟩
      exact ⟨transfer E hU ψ, (comm ψ).symm⟩
  · intro σ χ
    obtain ⟨τ,hτ⟩ := (AlgEquiv.restrictNormalHom_surjective E :
      Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) L)) σ
    have hr : τ.restrictNormal L = σ := hτ
    apply (transfer E hT).injective
    rw [← hr, comm, transfer_act, ha, transfer_act, comm]

end Langlands.TorusInvariant

namespace Langlands.GroupScheme

open Langlands.TorusInvariant

/-- An invariant additive on short exact sequences of tori remains additive
when the first map has finite kernel and the characters are exact in the middle. -/
theorem torusAdditiveInvariant : TorusAdditiveInvariantStatement.{u} := by
  intro F _ _ V _ _ w hw Z T U g hZ hT hU hg
  dsimp only
  intro e hi he ha
  obtain ⟨L,hfin,hgal,hZL,hTL,hUL⟩ := common hZ hT hU
  exact over_extension (E := AlgebraicClosure F) (L := L) (w := w) hw g hg hZL hTL hUL e hi he ha

end Langlands.GroupScheme
