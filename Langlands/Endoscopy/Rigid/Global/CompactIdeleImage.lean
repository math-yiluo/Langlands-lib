import Langlands.Endoscopy.Rigid.Global.CompactEquivariantImage
import Langlands.Endoscopy.Rigid.Global.NormOneCokernel
import Langlands.Global.PrincipalAdelesDiscreteProof

/-! # Compactness of the norm-one image of equivariant idèles

Use the finite Galois action over a splitting field and discreteness of the
principal idèles to apply the compact image lemma to the relation lattice.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.NormOneIdeleClass

universe u

section Principal

variable (K : Type u) [Field K] [NumberField K]

theorem discrete_principalIdeles : DiscreteTopology (principalIdeles K) := by
  have : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  let j : principalIdeles K → principalAdeles K := fun x => ⟨x.val.val, by
    obtain ⟨a, ha⟩ := x.property
    exact ⟨a.val, congrArg Units.val ha⟩⟩
  have hj : Continuous j := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective j := fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h))
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rw [show ({x} : Set (principalIdeles K)) = j ⁻¹' {j x} from Set.ext fun _ => hi.eq_iff.symm]
  exact (isOpen_discrete _).preimage hj

theorem t2_ideleClasses : T2Space (IdeleClasses K) := by
  have := adeles_t2Space K
  have : DiscreteTopology (principalIdeles K) := discrete_principalIdeles K
  have : IsClosed (principalIdeles K : Set (Ideles K)) := Subgroup.isClosed_of_discreteTopology
  exact inferInstanceAs (T2Space (Ideles K ⧸ principalIdeles K))

end Principal

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Norm-one class maps on the relations which admit equivariant idèle lifts. -/
abbrev normImage := equivImage (C := IdeleClasses E) (actX ι i) (ideleAction E)
  (ideleClassMap E).toMonoidHom (IdeleAbsoluteValue.ideleClass E).toMonoidHom.ker

variable {i E}

private theorem actionSection (hE : E.fixingSubgroup ≤ i.level.subgroup) :
    ∃ r : Gal(E/F) → Γ, ∀ g, ∃ s,
      actX ι i g = actX ι i (r s) ∧ ideleAction E g = ideleAction E (r s) := by
  let ρ : Γ →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  have hs : Function.Surjective ρ :=
    AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := AlgebraicClosure F)
  choose r hr using hs
  refine ⟨r, ?_⟩
  · intro g
    refine ⟨ρ g, ?_, ?_⟩
    · have hk : g * (r (ρ g))⁻¹ ∈ E.fixingSubgroup := by
        apply (E.mem_fixingSubgroup_iff _).mpr
        intro a ha
        have he : ρ (g * (r (ρ g))⁻¹) = 1 := by rw [map_mul, map_inv, hr, mul_inv_cancel]
        have e := AlgEquiv.restrictNormal_commutes (g * (r (ρ g))⁻¹) E (⟨a, ha⟩ : E)
        change algebraMap E (AlgebraicClosure F) (ρ _ _) = _ at e
        rw [he] at e
        exact e.symm
      calc
        _ = actX ι i (g * (r (ρ g))⁻¹) * actX ι i (r (ρ g)) := by
          rw [← map_mul, inv_mul_cancel_right]
        _ = _ := by rw [actX_of_mem ι i (hE hk), one_mul]
    · unfold ideleAction
      rw [show (r (ρ g)).restrictNormal E = g.restrictNormal E from hr (ρ g)]

private theorem compactCover (K : Type u) [Field K] [NumberField K] :
    ∃ S : Set (Ideles K), IsCompact S ∧
    ((IdeleAbsoluteValue.ideleClass K).toMonoidHom.ker : Set (IdeleClasses K)) ⊆
      ideleClassMap K '' S := by
  obtain ⟨S, hS, -, hcov⟩ := exists_isCompact_fundamentalSet K
  refine ⟨S, hS, ?_⟩
  · intro c hc
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨a, ha⟩ := hcov x hc
    refine ⟨diagonalUnits K a * x, ha, ?_⟩
    change ideleClassMap K _ = ideleClassMap K x
    rw [map_mul, ideleClassMap_diagonalUnits]
    exact one_mul (ideleClassMap K x)

omit [NumberField F] in
private theorem action_ker (g : Γ) (x : Ideles E) (hx : ideleClassMap E x = 1) :
    ideleClassMap E (ideleAction E g x) = 1 :=
  (congrArg (classAction E g) hx).trans (map_one _)

private theorem discreteKer (K : Type u) [Field K] [NumberField K] :
    DiscreteTopology (ideleClassMap K).toMonoidHom.ker := by
  rw [show (ideleClassMap K).toMonoidHom.ker = principalIdeles K from
    QuotientGroup.ker_mk' _]
  exact discrete_principalIdeles K

private theorem compactAux {K : Type u} [Field K] [NumberField K]
    {G : Type u} [Group G] {L : Type u} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L]
    (A : G →* Module.End ℤ L) (B : G → Ideles K →* Ideles K)
    {R : Type u} [Finite R] (r : R → G) (hr : ∀ g, ∃ s, A g = A (r s) ∧ B g = B (r s))
    (hc : ∀ g, Continuous (B g)) (π : Ideles K →* IdeleClasses K)
    [DiscreteTopology π.ker] (hπ : Continuous π)
    (hb : ∀ g x, π x = 1 → π (B g x) = 1)
    (N : Subgroup (IdeleClasses K)) (hN : IsCompact (N : Set (IdeleClasses K)))
    (hS : ∃ S : Set (Ideles K), IsCompact S ∧ (N : Set (IdeleClasses K)) ⊆ π '' S) :
    IsCompact (equivImage (C := IdeleClasses K) A B π N : Set (L → IdeleClasses K)) := by
  have : T2Space (IdeleClasses K) := t2_ideleClasses K
  obtain ⟨S, hs, hcov⟩ := hS
  exact isCompact_equivImage (C := IdeleClasses K) (J := Ideles K) A B π N
    (Module.Free.chooseBasis ℤ L) r hr hc hπ hb hN.isClosed S hs hcov

theorem isCompact_normImage (hE : E.fixingSubgroup ≤ i.level.subgroup) :
    IsCompact (normImage ι i E : Set (X ι i → IdeleClasses E)) := by
  have : Module.Finite ℤ (X ι i) := finite_X ι i
  have : Module.Free ℤ (X ι i) := free_X ι i
  obtain ⟨r, hr⟩ := actionSection ι hE
  have := discreteKer E
  exact compactAux (K := E) (actX ι i) (ideleAction E) r hr
    (fun g => (ideleEquiv (g.restrictNormal E).toRingEquiv).continuous)
    (ideleClassMap E).toMonoidHom (map_continuous (ideleClassMap E)) action_ker
    _ (isCompact_ker_ideleClass E) (compactCover E)

end Langlands.Endoscopy.Rigid.Global.LevelFirst
