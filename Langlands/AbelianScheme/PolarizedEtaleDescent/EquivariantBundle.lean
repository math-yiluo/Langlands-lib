import Langlands.AbelianScheme.PolarizedAbelianSchemeEtaleDescentStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizedBundleTransport
import Langlands.AlgebraicGeometry.Picard.EquivariantLineBundleOfRelationIso
import Langlands.AlgebraicGeometry.Picard.FamilyBaseChange
import Langlands.AlgebraicGeometry.Picard.RigidifiedCarrierIso
import Langlands.AlgebraicGeometry.Picard.AmpleMumfordTransport
import Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
import Langlands.GroupScheme.Descent.EtaleRelation

/-! # The equivariant diagonal Poincaré bundle of a polarization-preserving datum -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedEtaleDescent

open PolarizedFiniteLevel Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme.Descent

variable (P : Prerequisites.{u}) {B U : Scheme.{u}} {p : U ⟶ B} {A : AbelianScheme U}

/-- The diagonal Poincaré bundle `(1, λ)^* P` of a dual-valued map. -/
abbrev bundle (W : DualWitness A) (lam : A ⟶ W.dual P) : LineBundle A.X.left :=
  poincareDiagonalBundle A W.hasDual (W.parameterMap P lam)

theorem unitSection_comp_relativeDiagonal :
    unitSection A ≫ relativeDiagonal A =
      unitSection A ≫ (relativeSection A.X.hom (unitSection A) (unitSection_comp A)).app A.X := by
  have e := unitSection_comp A
  apply pullback.hom_ext <;> simp [relativeDiagonal, relativeSection, reassoc_of% e]

/-- The diagonal Poincaré bundle with the rigidification along the unit section inherited
from the rigidification of the Poincaré family. -/
def rigidifiedBundle (W : DualWitness A) (lam : A ⟶ W.dual P) :
    RigidifiedLineBundle (unitSection A) :=
  (RigidifiedLineBundle.pullback (relativeDiagonal A) (unitSection A)
      unitSection_comp_relativeDiagonal).obj
    ((RigidifiedLineBundle.relativePullback A.X.hom (unitSection A) (unitSection_comp A)
      (W.parameterMap P lam)).obj (poincareFamily A W.hasDual))

@[simp] theorem rigidifiedBundle_forget (W : DualWitness A) (lam : A ⟶ W.dual P) :
    (RigidifiedLineBundle.forget _).obj (rigidifiedBundle P W lam) = bundle P W lam :=
  rfl

variable (D : Datum p A.toGrp)

/-- The unit section of the relation scheme over the overlap. -/
abbrev relationUnit : Overlap p ⟶ D.relationScheme :=
  unitSection ((baseChange (fst p)).obj A)

/-- The overlap isomorphism of the datum as an isomorphism of abelian schemes. -/
abbrev overlapIso : (baseChange (fst p)).obj A ≅ (baseChange (snd p)).obj A :=
  ofGrpIso (A := (baseChange (fst p)).obj A) (B := (baseChange (snd p)).obj A) D.overlap

theorem target_eq : D.target = hom (overlapIso D).hom ≫ pullback.fst A.X.hom (snd p) :=
  rfl

@[reassoc] theorem relationUnit_source : relationUnit D ≫ D.source = fst p ≫ unitSection A :=
  unitSection_baseChange_fst (fst p) A

@[reassoc] theorem relationUnit_target : relationUnit D ≫ D.target = snd p ≫ unitSection A := by
  rw [target_eq, unitSection_comp_hom_assoc]
  exact unitSection_baseChange_fst (snd p) A

@[reassoc] theorem relationUnit_relationMap : relationUnit D ≫ D.relationMap = 𝟙 _ :=
  unitSection_comp ((baseChange (fst p)).obj A)

/-- A relation point whose source is a unit point is the unit point over its overlap
coordinate. -/
theorem relationMap_comp_relationUnit {T : Scheme.{u}} (r : T ⟶ D.relationScheme)
    (g : T ⟶ U) (h : r ≫ D.source = g ≫ unitSection A) :
    (r ≫ D.relationMap) ≫ relationUnit D = r := by
  have hg : g = r ≫ D.relationMap ≫ fst p := by
    have := congrArg (· ≫ A.X.hom) h
    simp only [Category.assoc, unitSection_comp, Category.comp_id] at this
    rw [← this, ← D.source_base]
  apply pullback.hom_ext
  · change (r ≫ D.relationMap) ≫ relationUnit D ≫ D.source = r ≫ D.source
    rw [relationUnit_source, h, hg]
    simp only [Category.assoc]
  · change (r ≫ D.relationMap) ≫ relationUnit D ≫ D.relationMap = r ≫ D.relationMap
    rw [relationUnit_relationMap, Category.comp_id]

variable {P} {W : DualWitness A} {lam : A ⟶ W.dual P}

/-- Compatibility of the polarization with the datum identifies the two pullbacks of the
diagonal Poincaré bundle to the relation scheme. -/
theorem nonempty_relation_iso (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    Nonempty ((LineBundle.pullback D.source).obj (bundle P W lam) ≅
      (LineBundle.pullback D.target).obj (bundle P W lam)) := by
  let W₁ := W.pullback P (fst p)
  let W₂ := W.pullback P (snd p)
  have hpar : W₁.parameterMap P (W.pullbackMap P (fst p) W₁ lam) =
      (groupHom (overlapIso D).hom).hom.hom ≫
        W₂.parameterMap P (W.pullbackMap P (snd p) W₂ lam) ≫
          dualSchemeMap homPicardZeroPullback (overlapIso D).hom W₁.hasDual W₂.hasDual := by
    have hc : DualWitness.transportMap P (overlapIso D) W₁ W₂
        (W.pullbackMap P (snd p) W₂ lam) = W.pullbackMap P (fst p) W₁ lam := hcompat
    rw [← hc]
    rfl
  rw [DualWitness.parameterMap_pullbackMap, DualWitness.parameterMap_pullbackMap] at hpar
  exact ⟨(poincareDiagonalBaseChangeIso P.universality (fst p) A W.hasDual _).symm ≪≫
    eqToIso (congrArg (poincareDiagonalBundle _ W₁.hasDual) hpar) ≪≫
    (poincareDiagonalHomPullbackIso (overlapIso D).hom W₁.hasDual W₂.hasDual _).symm ≪≫
    (LineBundle.pullback (hom (overlapIso D).hom)).mapIso
      (poincareDiagonalBaseChangeIso P.universality (snd p) A W.hasDual _) ≪≫
    (LineBundle.pullbackComp _ _).app _⟩

/-- A rigidified identification of the two pullbacks of the rigidified diagonal Poincaré
bundle to the relation scheme. -/
theorem nonempty_rigidified_relation_iso
    (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    Nonempty ((RigidifiedLineBundle.pullback D.source (fst p) (relationUnit_source D)).obj
        (rigidifiedBundle P W lam) ≅
      (RigidifiedLineBundle.pullback D.target (snd p) (relationUnit_target D)).obj
        (rigidifiedBundle P W lam)) :=
  RigidifiedLineBundle.nonempty_iso_of_forget_iso P.preservation
    ((baseChange (fst p)).obj A).X.hom (unitSection_comp _)
    (nonempty_relation_iso D hcompat).some

/-- The chosen rigidified identification of the two pullbacks. -/
def relationIso (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    (Scheme.Modules.pullback D.source).obj (rigidifiedBundle P W lam).obj.carrier ≅
      (Scheme.Modules.pullback D.target).obj (rigidifiedBundle P W lam).obj.carrier :=
  (RigidifiedLineBundle.forgetToRigidified _ ⋙ SchemeModule.RigidifiedModule.forget _).mapIso
    (nonempty_rigidified_relation_iso D hcompat).some

theorem relationIso_isRigidified (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    RelationIso.IsRigidified (rigidifiedBundle P W lam).obj (relationUnit_source D)
      (relationUnit_target D) (relationIso D hcompat).hom :=
  (nonempty_rigidified_relation_iso D hcompat).some.hom.hom.property

section Universal

/-- The universal composable pair of relation points: a point of the group over the first
coordinate of a triple overlap. -/
abbrev universalPair : Scheme.{u} := pullback A.X.hom (p1 p)

/-- The first relation point of the universal composable pair. -/
def universalFst : universalPair (A := A) (p := p) ⟶ D.relationScheme :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ p12 p) (by
    rw [pullback.condition]
    rfl)

@[reassoc (attr := simp)] theorem universalFst_source :
    universalFst D ≫ D.source = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem universalFst_relationMap :
    universalFst D ≫ D.relationMap = pullback.snd _ _ ≫ p12 p :=
  pullback.lift_snd _ _ _

/-- The second relation point of the universal composable pair. -/
def universalSnd : universalPair (A := A) (p := p) ⟶ D.relationScheme :=
  pullback.lift (universalFst D ≫ D.target) (pullback.snd _ _ ≫ p23 p) (by
    rw [Category.assoc, D.target_base, universalFst_relationMap_assoc, Category.assoc,
      pullback.condition])

@[reassoc (attr := simp)] theorem universalSnd_source :
    universalSnd D ≫ D.source = universalFst D ≫ D.target :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem universalSnd_relationMap :
    universalSnd D ≫ D.relationMap = pullback.snd _ _ ≫ p23 p :=
  pullback.lift_snd _ _ _

/-- The unit section of the universal pair over the triple overlap. -/
def universalUnit : Triple p ⟶ universalPair (A := A) (p := p) :=
  pullback.lift (p1 p ≫ unitSection A) (𝟙 _) (by simp)

@[reassoc (attr := simp)] theorem universalUnit_fst :
    universalUnit (A := A) (p := p) ≫ pullback.fst _ _ = p1 p ≫ unitSection A :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem universalUnit_snd :
    universalUnit (A := A) (p := p) ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

instance universalPair_appTop_isIso :
    IsIso (pullback.snd A.X.hom (p1 p)).appTop :=
  smoothProperConnectedGlobalFunctions _ _ (pullback.snd A.X.hom (p1 p)) inferInstance
    inferInstance inferInstance ⊤

/-- Every composable pair of relation points factors through the universal pair. -/
theorem universalPair_universal (T : Scheme.{u}) (r₁ r₂ : T ⟶ D.relationScheme)
    (h : r₁ ≫ D.target = r₂ ≫ D.source) :
    ∃ k : T ⟶ universalPair (A := A) (p := p), k ≫ universalFst D = r₁ ∧
      k ≫ universalSnd D = r₂ := by
  let z : T ⟶ Triple p := pullback.lift (r₁ ≫ D.relationMap) (r₂ ≫ D.relationMap) (by
    rw [Category.assoc, ← D.target_base, ← Category.assoc, h, Category.assoc,
      D.source_base, Category.assoc])
  have hz₁ : z ≫ p12 p = r₁ ≫ D.relationMap := pullback.lift_fst _ _ _
  have hz₂ : z ≫ p23 p = r₂ ≫ D.relationMap := pullback.lift_snd _ _ _
  let k : T ⟶ universalPair (A := A) (p := p) := pullback.lift (r₁ ≫ D.source) z (by
    rw [Category.assoc, D.source_base, ← Category.assoc, ← hz₁, Category.assoc])
  have hk₁ : k ≫ pullback.fst _ _ = r₁ ≫ D.source := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd _ _ = z := pullback.lift_snd _ _ _
  have e₁ : k ≫ universalFst D = r₁ := by
    apply pullback.hom_ext
    · change k ≫ universalFst D ≫ D.source = r₁ ≫ D.source
      rw [universalFst_source, hk₁]
    · change k ≫ universalFst D ≫ D.relationMap = r₁ ≫ D.relationMap
      rw [universalFst_relationMap, reassoc_of% hk₂, hz₁]
  refine ⟨k, e₁, ?_⟩
  apply pullback.hom_ext
  · change k ≫ universalSnd D ≫ D.source = r₂ ≫ D.source
    rw [universalSnd_source, reassoc_of% e₁, h]
  · change k ≫ universalSnd D ≫ D.relationMap = r₂ ≫ D.relationMap
    rw [universalSnd_relationMap, reassoc_of% hk₂, hz₂]

end Universal

section Cocycle

variable (hcompat : PolarizedEtaleDescentCompatible P D W lam)
  (q₃ : universalPair (A := A) (p := p) ⟶ D.relationScheme)
  (ht : q₃ ≫ D.source = universalFst D ≫ D.source)
  (hs : q₃ ≫ D.target = universalSnd D ≫ D.target)

theorem universalUnit_fst_relationUnit :
    (universalUnit ≫ universalFst D ≫ D.relationMap) ≫ relationUnit D =
      universalUnit ≫ universalFst D := by
  have := relationMap_comp_relationUnit D (universalUnit ≫ universalFst D) (p1 p)
    (by rw [Category.assoc, universalFst_source, universalUnit_fst])
  simpa only [Category.assoc] using this

theorem universalUnit_snd_source :
    universalUnit ≫ universalSnd D ≫ D.source = p2 p ≫ unitSection A := by
  rw [universalSnd_source, ← Category.assoc, ← universalUnit_fst_relationUnit D]
  simp only [Category.assoc, relationUnit_target, universalFst_relationMap_assoc,
    universalUnit_snd_assoc, p2]

theorem universalUnit_snd_relationUnit :
    (universalUnit ≫ universalSnd D ≫ D.relationMap) ≫ relationUnit D =
      universalUnit ≫ universalSnd D := by
  have := relationMap_comp_relationUnit D (universalUnit ≫ universalSnd D) (p2 p)
    (by rw [Category.assoc, universalUnit_snd_source])
  simpa only [Category.assoc] using this

include ht in
theorem universalUnit_comp_relationUnit :
    (universalUnit ≫ q₃ ≫ D.relationMap) ≫ relationUnit D = universalUnit ≫ q₃ := by
  have := relationMap_comp_relationUnit D (universalUnit ≫ q₃) (p1 p)
    (by rw [Category.assoc, ht, universalFst_source, universalUnit_fst])
  simpa only [Category.assoc] using this

include ht in
theorem universalUnit_comp_fst :
    (universalUnit ≫ q₃ ≫ D.relationMap) ≫ fst p = p1 p := by
  rw [Category.assoc, Category.assoc, ← D.source_base, ← Category.assoc q₃, ht,
    universalFst_source, universalUnit_fst_assoc, unitSection_comp, Category.comp_id]

include hs in
theorem universalUnit_comp_snd :
    (universalUnit ≫ q₃ ≫ D.relationMap) ≫ snd p = p3 p := by
  rw [Category.assoc, Category.assoc, ← D.target_base, ← Category.assoc q₃, hs]
  simp only [Category.assoc, D.target_base, universalSnd_relationMap_assoc,
    universalUnit_snd_assoc, p3]

/-- The cocycle identity for the chosen rigidified identification on the universal
composable pair. -/
theorem relationIso_universal :
    Scheme.Modules.transport (universalFst D) rfl (universalSnd_source D).symm
          (relationIso D hcompat).hom ≫
        Scheme.Modules.transport (universalSnd D) rfl rfl (relationIso D hcompat).hom =
      Scheme.Modules.transport q₃ ht hs (relationIso D hcompat).hom := by
  have hM : IsLocallyFreeRankOne (rigidifiedBundle P W lam).obj.carrier :=
    (rigidifiedBundle P W lam).property
  have h₁ : (universalUnit ≫ universalFst D ≫ D.relationMap) ≫ fst p = p1 p := by
    simp only [Category.assoc, universalFst_relationMap_assoc, universalUnit_snd_assoc, p1]
  have h₂ : (universalUnit ≫ universalFst D ≫ D.relationMap) ≫ snd p = p2 p := by
    simp only [Category.assoc, universalFst_relationMap_assoc, universalUnit_snd_assoc, p2]
  have h₃ : (universalUnit ≫ universalSnd D ≫ D.relationMap) ≫ fst p = p2 p := by
    simp only [Category.assoc, universalSnd_relationMap_assoc, universalUnit_snd_assoc, p23_fst]
  have h₄ : (universalUnit ≫ universalSnd D ≫ D.relationMap) ≫ snd p = p3 p := by
    simp only [Category.assoc, universalSnd_relationMap_assoc, universalUnit_snd_assoc, p3]
  exact (relationIso_isRigidified D hcompat).cocycle hM (universalFst D) (universalSnd D) q₃
    (universalSnd_source D).symm ht hs (pullback.snd A.X.hom (p1 p)) universalUnit
    universalUnit_snd (p1 p) (p2 p) (p3 p)
    (universalUnit ≫ universalFst D ≫ D.relationMap)
    (universalUnit ≫ universalSnd D ≫ D.relationMap) (universalUnit ≫ q₃ ≫ D.relationMap)
    (universalUnit_fst_relationUnit D) (universalUnit_snd_relationUnit D)
    (universalUnit_comp_relationUnit D q₃ ht) h₁ h₂ h₃ h₄
    (universalUnit_comp_fst D q₃ ht) (universalUnit_comp_snd D q₃ hs)

end Cocycle

/-- The rigidified identification of the two pullbacks satisfies the cocycle condition on
the relation scheme. -/
theorem relationIso_cocycle (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    RelationIso.RelationCocycle (t := D.source) (s := D.target)
      ((RigidifiedLineBundle.forget _).obj (rigidifiedBundle P W lam))
      (relationIso D hcompat).hom := by
  obtain ⟨q₃, ht, hs⟩ := D.relation_trans _ (universalFst D) (universalSnd D)
    (universalSnd_source D).symm
  exact RelationIso.relationCocycle_forget_of_universal (rigidifiedBundle P W lam)
    (fun _ _ h₁ h₂ => D.relation_hom_ext h₁ h₂) (relationIso D hcompat).hom
    (universalFst D) (universalSnd D) q₃ (universalSnd_source D).symm ht hs
    (universalPair_universal D) (relationIso_universal D hcompat q₃ ht hs)

variable [Etale p]

/-- The equivariant structure on the diagonal Poincaré bundle of a polarization preserved
by the datum. -/
def equivariantBundle (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    EquivariantLineBundle D.etaleRelation :=
  EquivariantLineBundle.ofRelationIso (E := D.etaleRelation)
    (L := (RigidifiedLineBundle.forget _).obj (rigidifiedBundle P W lam))
    (t := D.source) (s := D.target) (fun _ _ => Iff.rfl)
    (fun _ _ h₁ h₂ => D.relation_hom_ext h₁ h₂)
    (relationIso D hcompat) (relationIso_cocycle D hcompat)

@[simp] theorem equivariantBundle_bundle
    (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    (equivariantBundle D hcompat).bundle = bundle P W lam :=
  rfl

end Langlands.AbelianScheme.PolarizedEtaleDescent
