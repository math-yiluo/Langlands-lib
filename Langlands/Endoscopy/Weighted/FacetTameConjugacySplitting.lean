import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.TameDescentProof
import Langlands.Endoscopy.Weighted.JointAction
import Langlands.GroupScheme.Torus.FixedFieldSplitting
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.LocalField.FiniteGaloisCocyclesProof

/-! # Tame splitting for all maximal tori in a chart group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.TameConjugacy

open GroupScheme Nonstandard LocalGalois.Separable

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The inertia orbit of an element in the field cut out by a representation has
cardinality dividing the order of the image. -/
private theorem orbit_dvd {G : Type*} [Group G] (f : Gal(K/F) →* G)
    (E : IntermediateField F K) (hE : E.fixingSubgroup = f.ker) (z : K) (hz : z ∈ E) :
    Nat.card (MulAction.orbit (separableInertia F) z) ∣ Nat.card f.range := by
  let incl := (separableInertia F).subtype
  have h : (f.comp incl).ker ≤ MulAction.stabilizer (separableInertia F) z := by
    intro σ hσ
    have hm : incl σ ∈ E.fixingSubgroup := by rw [hE]; exact hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hm z hz
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
  refine (Subgroup.index_dvd_of_le h).trans ?_
  rw [Subgroup.index_ker]
  apply Subgroup.card_dvd_of_le
  rintro _ ⟨σ, rfl⟩
  exact ⟨incl σ, rfl⟩

/-- The field of definition of a finite rank lattice action is tame if its rank is
at most the residue characteristic minus two. -/
private theorem lattice_field (B : TameFrame A) {X : Type*} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (hp : (ringChar k).Prime)
    (hr : Module.finrank ℤ X + 2 ≤ ringChar k) (ρ : Representation ℤ Gal(K/F) X)
    (L : IntermediateField F K) [FiniteDimensional F L]
    (hL : ∀ σ ∈ L.fixingSubgroup, ρ σ = 1) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ IsGalois F E ∧ E ≤ B.tameField ∧
      ∀ σ ∈ E.fixingSubgroup, ρ σ = 1 := by
  let f : Gal(K/F) →* X ≃ₗ[ℤ] X :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ X).toMonoidHom.comp ρ.asGroupHom
  have hk (σ : Gal(K/F)) : σ ∈ f.ker ↔ ρ σ = 1 := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      exact LinearMap.ext fun x => LinearEquiv.congr_fun h x
    · intro h
      exact LinearEquiv.ext fun x => LinearMap.congr_fun h x
  have ho : IsOpen (f.ker : Set Gal(K/F)) :=
    Subgroup.isOpen_mono (fun σ hσ => (hk σ).mpr (hL σ hσ)) L.fixingSubgroup_isOpen
  obtain ⟨E, hdeg, hker, -⟩ := Langlands.LocalField.galoisFactorOfOpenKernel f ho
  have : Finite f.range := Nat.finite_of_card_ne_zero (by rw [← hdeg]; exact Module.finrank_pos.ne')
  have hn : ¬ringChar k ∣ Nat.card f.range :=
    not_dvd_card_of_lattice hp hr f.range.subtype Subtype.val_injective
  refine ⟨E.toIntermediateField, E.finiteDimensional, E.isGalois, ?_, ?_⟩
  · intro z hz
    exact tameDescent B z fun hd => hn (hd.trans (orbit_dvd f E.toIntermediateField hker z hz))
  · intro σ hσ
    exact (hk σ).mp (hker.le hσ)

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {C : Chart R P} {N : ℕ}
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Identify the absolute characters of any maximal torus with the chart lattice. -/
private theorem character_iso {a : T.toGrp ⟶ C.G} (ha : IsMaximalTorus a) :
    Nonempty (D.X ≃ₗ[ℤ] characterLattice ((TC).obj T)) := by
  have := C.p.isConnectedReductive.smooth
  have := C.p.isConnectedReductive.isAffineHom
  have := C.p.isConnectedReductive.connectedSpace
  have hm := (maximalTorusBaseChange F K C.G T a ha.1 ha.2.1).mp ha
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T ha.1
  obtain ⟨-, e, -⟩ := smoothMaximalSplitTorusConjugacy K ((BC).obj C.G)
    C.p.toSplitPinning.torus ((TC).obj T) C.torusIncl ((BC).map a)
    C.isMaximalSplitTorus_torusIncl (hm.isMaximalSplitTorus hs)
  let e' : C.p.toSplitPinning.torus ≅ (TC).obj T := CommGroupScheme.isoOfGroupIso e
  exact ⟨C.L.weight.trans (characterLattice.congr e').toIntLinearEquiv⟩

private theorem exists_tame_splitting (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {a : T.toGrp ⟶ C.G} (ha : IsMaximalTorus a) :
    ∃ E : IntermediateField F K, E ≤ B.tameField ∧
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp) := by
  obtain ⟨e⟩ := character_iso ha
  have : Module.Free ℤ (characterLattice ((TC).obj T)) := Module.Free.of_equiv e
  have : Module.Finite ℤ (characterLattice ((TC).obj T)) := Module.Finite.equiv e
  have hbound : Module.finrank ℤ (characterLattice ((TC).obj T)) + 2 ≤ ringChar k := by
    rw [← e.finrank_eq]
    exact (Nat.add_le_add_right hr 2).trans hp.2.1
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T ha.1
  obtain ⟨L, hL, hfix⟩ := torusLatticeGaloisContinuity F K T hs
  obtain ⟨E, hE, hg, ht, hker⟩ := lattice_field B hp.1 hbound
    (characterLattice.galoisRepresentation F K T) L fun σ hσ =>
      (hfix σ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ)).1
  refine ⟨E, ht, isSplitTorus_of_fixingSubgroup T ha.1 E fun σ hσ χ => ?_⟩
  rw [hker σ hσ, Module.End.one_apply]

/-- Both maximal tori split over one subfield of the framed tame field. -/
theorem common_splitting (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {s : S.toGrp ⟶ C.G} (hs : IsMaximalTorus s)
    {a : T.toGrp ⟶ C.G} (ha : IsMaximalTorus a) :
    ∃ E : IntermediateField F K, E ≤ B.tameField ∧
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj S.toGrp) ∧
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp) := by
  obtain ⟨L, hL, hl⟩ := exists_tame_splitting hp hr hs
  obtain ⟨M, hM, hm⟩ := exists_tame_splitting hp hr ha
  exact ⟨L ⊔ M, sup_le hL hM, WeilProductRestriction.isSplitTorus_of_le
    (le_sup_left : L ≤ L ⊔ M) hl, WeilProductRestriction.isSplitTorus_of_le
    (le_sup_right : M ≤ L ⊔ M) hm⟩

end Langlands.Endoscopy.Weighted.Facet.TameConjugacy
