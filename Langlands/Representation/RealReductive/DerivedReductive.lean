import Langlands.Representation.RealReductive.DerivedPolynomialCentre
import Langlands.Representation.RealReductive.DerivedCentreSurjection
import Langlands.Representation.RealReductive.ZeroGroupCentre

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

theorem cartan_mem_commutator (g : G) (hg : g ∈ commutator G) : R.cartan g ∈ commutator G := by
  have h := map_commutator_of_surjective (f := R.cartan.toMonoidHom) R.cartan.surjective
  exact h ▸ (show R.cartan g ∈ (commutator G).map R.cartan.toMonoidHom from ⟨g, hg, rfl⟩)

section Derived

variable [ConnectedSpace G]

local notation "D" => commutator G
local notation "E" => R.polynomialEnvelope (commutator G)
local notation "C" => Subgroup.connectedComponentOfOne (R.polynomialEnvelope (commutator G))

private theorem commutator_le_envelopeComponent : (D).subgroupOf E ≤ C := by
  have := connectedSpace_commutator (G := G)
  let f := Subgroup.inclusion (R.le_polynomialEnvelope D)
  have hc : Continuous f := continuous_subtype_val.subtype_mk _
  intro x hx
  exact (isPreconnected_range hc).subset_connectedComponent (show (1 : E) ∈ Set.range f from
    ⟨1, map_one _⟩) ⟨⟨x, hx⟩, rfl⟩

private theorem finite_center_envelopeComponent : Finite (Subgroup.center C) := by
  have := R.finite_center_inter_derivedEnvelope
  let j : C →* G := (E).subtype.comp (C).subtype
  have h (z : Subgroup.center C) : j z.1 ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨⟨d,t⟩, rfl⟩ := R.surjective_derivedCentreMultiplication g
    rw [derivedCentreMultiplication_apply]
    have hd : (d : G) * j z.1 = j z.1 * d := by
      let a : E := ⟨d, R.le_polynomialEnvelope D d.2⟩
      let b : C := ⟨a, R.commutator_le_envelopeComponent (show a ∈ (D).subgroupOf E from d.2)⟩
      simpa only [map_mul] using! congrArg j (Subgroup.mem_center_iff.mp z.2 b)
    have ht := Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center t.2) (j z.1)
    rw [mul_assoc, ← ht, ← mul_assoc, hd, mul_assoc]
  exact Finite.of_injective (fun z : Subgroup.center C =>
    (⟨j z.1, z.1.1.2, h z⟩ : {x : G // x ∈ E ∧ x ∈ Subgroup.center G}))
    fun _ _ he => by
      have e := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext (Subtype.ext e))

/-- The commutator subgroup is the identity component of its polynomial envelope. -/
theorem commutator_subgroupOf_eq_component : (D).subgroupOf E = C := by
  refine le_antisymm R.commutator_le_envelopeComponent ?_
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have := R.finite_center_envelopeComponent
  let S := (R.envelopeReductive D R.cartan_mem_commutator).identityComponent
  let j : C →* G := (E).subtype.comp (C).subtype
  have hle : (commutator C).map j ≤ D := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  intro x hx
  exact hle ⟨⟨x, hx⟩, by rw [S.commutator_eq_top_of_finite_center]; trivial, rfl⟩

/-- The linear reductive realization on the abstract commutator subgroup. -/
def derivedReductive : RealReductiveGroup A D :=
  R.reductiveOfOpenEnvelope D D R.cartan_mem_commutator R.cartan_mem_commutator
    (R.le_polynomialEnvelope D) (by
      rw [R.commutator_subgroupOf_eq_component]
      exact (R.envelopeReductive D R.cartan_mem_commutator).isOpen_connectedComponentOfOne)

@[simp] theorem derivedReductive_toUnits (d : D) : R.derivedReductive.toUnits d = R.toUnits d := rfl

@[simp] theorem derivedReductive_dagger : R.derivedReductive.dagger = R.dagger := rfl

theorem derivedReductive_semisimple : LieAlgebra.HasTrivialRadical ℝ R.derivedReductive.lieAlgebra := by
  have := connectedSpace_commutator (G := G)
  have := R.finite_center_commutator
  exact ⟨R.derivedReductive.hasCentralRadical_lieAlgebra.radical_eq_center.trans
    R.derivedReductive.lieCenter_eq_bot_of_finite_center⟩

end Derived

/-- The centre is cut out inside the group by real polynomial equations. -/
theorem polynomialEnvelope_center : R.polynomialEnvelope (Subgroup.center G) = Subgroup.center G := by
  refine le_antisymm ?_ (R.le_polynomialEnvelope _)
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  apply R.commute_of_commute_toUnits
  show (R.toUnits g : A) * R.toUnits z = (R.toUnits z : A) * R.toUnits g
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  let p := l.comp (LinearMap.mulLeft ℝ (R.toUnits g : A) - LinearMap.mulRight ℝ (R.toUnits g : A))
  apply hz _ (dual_mem_polynomialFunctions p)
  intro x hx
  have he := congrArg (fun y : G => (R.toUnits y : A)) (Subgroup.mem_center_iff.mp hx g)
  simp only [map_mul, Units.val_mul] at he
  change l ((R.toUnits g : A) * R.toUnits x - (R.toUnits x : A) * R.toUnits g) = 0
  rw [he, sub_self, map_zero]

def centerReductive : RealReductiveGroup A (Subgroup.center G) :=
  R.reductiveOfOpenEnvelope _ _ (fun _ => R.cartan_mem_center) (fun _ => R.cartan_mem_center)
    (R.le_polynomialEnvelope (Subgroup.center G)) (by rw [R.polynomialEnvelope_center]; simp)

theorem cartan_mem_centreIdentityComponent (g : G) (hg : g ∈ centreIdentityComponent G) :
    R.cartan g ∈ centreIdentityComponent G := by
  obtain ⟨z, hz, rfl⟩ := hg
  let S := R.centerReductive
  refine ⟨S.cartan z, S.cartan_mem_connectedComponentOfOne hz, ?_⟩
  apply R.toUnits_injective
  exact (S.toUnits_cartan z).trans (R.toUnits_cartan z).symm

/-- The inherited realization on the identity component of the centre. -/
def centralReductive : RealReductiveGroup A (centreIdentityComponent G) :=
  R.reductiveOfOpenEnvelope (Subgroup.center G) _ (fun _ => R.cartan_mem_center)
    R.cartan_mem_centreIdentityComponent (centreIdentityComponent_le_center.trans
      (R.le_polynomialEnvelope _)) (by
      rw [R.polynomialEnvelope_center]
      have he : (centreIdentityComponent G).subgroupOf (Subgroup.center G) =
          Subgroup.connectedComponentOfOne (Subgroup.center G) := by
        ext z
        constructor
        · rintro ⟨x, hx, hxz⟩
          exact (show x = z from Subtype.ext hxz) ▸ hx
        · exact fun hz => ⟨z, hz, rfl⟩
      rw [he]
      exact R.centerReductive.isOpen_connectedComponentOfOne)

@[simp] theorem centralReductive_toUnits (z : centreIdentityComponent G) :
    R.centralReductive.toUnits z = R.toUnits z := rfl

@[simp] theorem centralReductive_dagger : R.centralReductive.dagger = R.dagger := rfl

theorem connectedSpace_centreIdentityComponent : ConnectedSpace (centreIdentityComponent G) := by
  apply isConnected_iff_connectedSpace.mp
  exact (isConnected_connectedComponent (x := (1 : Subgroup.center G))).image
    (Subgroup.center G).subtype continuous_subtype_val.continuousOn

theorem compactSpace_centreIdentityComponent (h : IsCompact (Subgroup.center G : Set G)) :
    CompactSpace (centreIdentityComponent G) := by
  have := isCompact_iff_compactSpace.mp h
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_connectedComponent (x := (1 : Subgroup.center G))).isCompact.image
    (show Continuous (Subgroup.center G).subtype from continuous_subtype_val)

end Langlands.RealReductive.RealReductiveGroup
