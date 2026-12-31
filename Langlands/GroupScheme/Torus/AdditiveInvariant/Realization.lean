import Langlands.GroupScheme.Torus.AdditiveInvariant.FiniteGroup
import Langlands.GroupScheme.Torus.AdditiveInvariant
import Langlands.GroupScheme.Torus.GaloisLatticeRealizationProof
import Langlands.GroupScheme.Torus.MultiplicativeTypeGaloisExactnessProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Torus.CharacterFaithfullyFlat

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped MonoidAlgebra CategoryTheory.MonObj
namespace Langlands.TorusInvariant

abbrev Tori (F : Type u) [Field F] := CommGroupScheme (Spec (CommRingCat.of F))

variable {F L V : Type u} [Field F] [Field L] [Algebra F L] [AddCommGroup V]

def OnTori (w : Tori F → V) : Prop :=
  ∀ {K B H : Tori F} (i : K.toGrp ⟶ B.toGrp) (p : B.toGrp ⟶ H.toGrp),
    IsTorus K.toGrp → IsTorus B.toGrp → IsTorus H.toGrp → IsClosedSubgroup i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p → w B = w K + w H

abbrev Ch (L : Type u) [Field L] [Algebra F L] (T : Tori F) :=
  characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)

/-- A torus split by `L` with specified identification of its character lattice. -/
structure Model (F L : Type u) [Field F] [Field L] [Algebra F L]
    (M : Type u) [AddCommGroup M] [Module ℤ[Gal(L/F)] M] where
  T : Tori F
  split : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp
  e : M ≃+ Ch L T
  act : ∀ (σ : Gal(L/F)) m, e (MonoidAlgebra.of ℤ _ σ • m) =
    characterLattice.galoisRepresentation F L T σ (e m)

variable [FiniteDimensional F L] [IsGalois F L]

/-- Choose a torus for each lattice. -/
def realize (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (M : Type u) [AddCommGroup M] [Module ℤ[Gal(L/F)] M]
    [Module.Finite ℤ M] [Module.Free ℤ M] : Model F L M := by
  apply Classical.choice
  obtain ⟨T,e,hs,he⟩ := torusGaloisLatticeRealization F L M
    (Representation.ofModule' (k := ℤ) (G := Gal(L/F)) M)
  exact ⟨⟨T,hs,e,he⟩⟩

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module ℤ[Gal(L/F)] A] [Module ℤ[Gal(L/F)] B] [Module ℤ[Gal(L/F)] C] {w : Tori F → V}

namespace Model

omit [FiniteDimensional F L] [IsGalois F L] in
lemma torus (X : Model F L A) : IsTorus X.T.toGrp := ⟨L, inferInstance, inferInstance, X.split⟩

def transport (X : Model F L A) (Y : Model F L B) (f : A →ₗ[ℤ[Gal(L/F)]] B) :
    Ch L X.T →+ Ch L Y.T :=
  Y.e.toAddMonoidHom.comp (f.toAddMonoidHom.comp X.e.symm.toAddMonoidHom)

omit [FiniteDimensional F L] [IsGalois F L] in
lemma transport_e (X : Model F L A) (Y : Model F L B) (f : A →ₗ[ℤ[Gal(L/F)]] B) (a : A) :
    X.transport Y f (X.e a) = Y.e (f a) := by simp [transport]

omit [FiniteDimensional F L] [IsGalois F L] in
lemma equivariant (X : Model F L A) (Y : Model F L B) (f : A →ₗ[ℤ[Gal(L/F)]] B)
    (σ : Gal(L/F)) (χ : Ch L X.T) :
    X.transport Y f (characterLattice.galoisRepresentation F L X.T σ χ) =
      characterLattice.galoisRepresentation F L Y.T σ (X.transport Y f χ) := by
  obtain ⟨a,rfl⟩ := X.e.surjective χ
  rw [← X.act, transport_e, map_smul, Y.act, transport_e]

lemma lift (X : Model F L A) (Y : Model F L B) (f : A →ₗ[ℤ[Gal(L/F)]] B) :
    ∃ g : Y.T ⟶ X.T, ∀ χ : Ch L X.T,
      (CommGroupScheme.baseChange (algebraBaseMap F L)).map g ≫ χ = X.transport Y f χ :=
  (X.split.existsUnique_hom_of_equivariant_characterMap (X.transport Y f)
    (X.equivariant Y f)).exists

omit [FiniteDimensional F L] [IsGalois F L] in
lemma fg (X : Model F L A) : AddGroup.FG (Ch L X.T) :=
  Module.Finite.iff_addGroup_fg.mp
    (TorusSurjectionIsogenySection.characterLattice_free_finite X.split).2

omit [FiniteDimensional F L] [IsGalois F L] in
lemma lattice (X : Model F L A) : Module.Free ℤ A ∧ Module.Finite ℤ A := by
  obtain ⟨_,_⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite X.split
  exact ⟨Module.Free.of_equiv X.e.symm.toIntLinearEquiv,
    Module.Finite.equiv X.e.symm.toIntLinearEquiv⟩

def diagonal (X : Model F L A) : (CommGroupScheme.baseChange (algebraBaseMap F L)).obj X.T ≅
    Diagonalizable.groupScheme (CommRingCat.of L) (Ch L X.T) :=
  CommGroupScheme.isoOfGroupIso (Diagonalizable.splitTorusDiagonalizableIso _ X.split)

end Model

lemma OnTori.exact (hw : OnTori w) (X : Model F L A) (Y : Model F L B) (Z : Model F L C)
    (i : A →ₗ[ℤ[Gal(L/F)]] B) (p : B →ₗ[ℤ[Gal(L/F)]] C) (hi : Function.Injective i)
    (he : Function.Exact i p) (hp : Function.Surjective p) : w Y.T = w X.T + w Z.T := by
  obtain ⟨q,hq⟩ := X.lift Y i
  obtain ⟨j,hj⟩ := Y.lift Z p
  have := X.fg
  have := Y.fg
  have := Z.fg
  rw [add_comm]
  suffices h : IsClosedSubgroup (CommGroupScheme.groupHom j) ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (CommGroupScheme.groupHom j))
        (CommGroupScheme.groupHom q) from hw _ _ Z.torus Y.torus X.torus h.1 h.2
  apply (multiplicativeTypeGaloisExactness F L Z.T Y.T X.T _ _ _ Z.diagonal Y.diagonal
    X.diagonal j q).mpr
  dsimp only
  rw [funext hq, funext hj]
  refine ⟨X.equivariant Y i, Y.equivariant Z p, ?_, ?_, ?_⟩
  · exact Y.e.injective.comp (hi.comp X.e.symm.injective)
  · intro b
    obtain ⟨b,rfl⟩ := Y.e.surjective b
    dsimp only
    rw [Model.transport_e, map_eq_zero_iff _ Z.e.injective, he b]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨X.e a, Model.transport_e _ _ _ _⟩
    · rintro ⟨a,ha⟩
      exact ⟨X.e.symm a, Y.e.injective ha⟩
  · exact Z.e.surjective.comp (hp.comp Y.e.symm.surjective)

/-- Independence of the realizing torus follows by using a zero quotient twice. -/
lemma OnTori.unique (hw : OnTori w) (X Y : Model F L A) : w X.T = w Y.T := by
  obtain ⟨_,_⟩ := X.lattice
  let P := (⊥ : Submodule ℤ[Gal(L/F)] A)
  have := free_sub P
  have := finite_sub P
  let Z := realize F L P
  have aux (U : Model F L A) : w X.T = w U.T + w Z.T :=
    hw.exact U X Z LinearMap.id 0 Function.injective_id
      (fun a => ⟨fun _ => ⟨a,rfl⟩, fun _ => rfl⟩) (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  exact add_right_cancel ((aux X).symm.trans (aux Y))

open Classical in
def latticeValue (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (w : Tori F → V) : Value ℤ[Gal(L/F)] V := fun M _ _ =>
  if h : Module.Finite ℤ M ∧ Module.Free ℤ M then
    let := h.1
    let := h.2
    w (realize F L M).T
  else 0

lemma OnTori.value (hw : OnTori w) (X : Model F L A) : latticeValue F L w A = w X.T := by
  unfold latticeValue
  rw [dite_eq_left X.lattice.symm]
  exact hw.unique _ X

lemma OnTori.additive (hw : OnTori w) : LatticeAdditive (latticeValue F L w) := by
  intro A B C _ _ _ _ _ _ _ _ _ i p hi he hp
  have : Module.Finite ℤ A := Module.Finite.of_injective i.toAddMonoidHom.toIntLinearMap hi
  have : Module.Free ℤ A := Module.Free.of_equiv
    (LinearEquiv.ofInjective i.toAddMonoidHom.toIntLinearMap hi).symm
  have : Module.Finite ℤ C := Module.Finite.of_surjective p.toAddMonoidHom.toIntLinearMap hp
  rw [hw.value (realize F L A), hw.value (realize F L B), hw.value (realize F L C)]
  exact hw.exact _ _ _ i p hi he hp

/-- Additivity survives a finite cokernel of the last map of character lattices. -/
lemma OnTori.finite_cokernel [Module ℚ V] (hw : OnTori w)
    (X : Model F L A) (Y : Model F L B) (Z : Model F L C)
    (i : A →ₗ[ℤ[Gal(L/F)]] B) (p : B →ₗ[ℤ[Gal(L/F)]] C) (hi : Function.Injective i)
    (he : Function.Exact i p) (hp : Finite (C ⧸ LinearMap.range p)) :
    w Y.T = w Z.T + w X.T := by
  obtain ⟨_,_⟩ := X.lattice
  obtain ⟨_,_⟩ := Y.lattice
  obtain ⟨_,_⟩ := Z.lattice
  have : Module.Finite ℤ ℤ[Gal(L/F)] := Module.Finite.of_basis (MonoidAlgebra.basis _ ℤ)
  have : Module.Free ℤ ℤ[Gal(L/F)] := Module.Free.of_basis (MonoidAlgebra.basis _ ℤ)
  have ha : LatticeAdditive (latticeValue F L w) := hw.additive
  have h : Additive (extend (latticeValue F L w)) := ha.additive
  have hex : Function.Exact i p.rangeRestrict := fun b => by
    rw [← he b]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  rw [← hw.value X, ← hw.value Y, ← hw.value Z, ← ha.agrees A, ← ha.agrees B, ← ha.agrees C,
    h i p.rangeRestrict hi hex p.surjective_rangeRestrict, h.quot (LinearMap.range p),
    h.finiteGroup (C ⧸ LinearMap.range p), add_zero, add_comm]

end Langlands.TorusInvariant
