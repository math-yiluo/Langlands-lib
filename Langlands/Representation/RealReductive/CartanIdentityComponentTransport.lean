import Langlands.Representation.RealReductive.HarishChandraParameter

/-!
# Cartan subalgebras and character differentials on the identity component

The identity component has the same Lie algebra. The ensuing Cartan equivalence
preserves compactness, and restriction of characters preserves analytical
integrality of their differentials.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "S" => R.identityComponent

/-- The Lie algebra equivalence from `G` to its identity component, acting as the
identity on the image in the ambient algebra. -/
def lieEquivToIdentityComponent : R.lieAlgebra ≃ₗ⁅ℝ⁆ (S).lieAlgebra :=
  LieEquiv.ofEq _ _ (congrArg (fun L : LieSubalgebra ℝ A => (L : Set A))
    R.identityComponent_lieAlgebra.symm)

@[simp]
theorem coe_lieEquivToIdentityComponent (X : R.lieAlgebra) :
    (R.lieEquivToIdentityComponent X : A) = (X : A) := rfl

/-- A subalgebra of `𝔤`, viewed in the Lie algebra of the identity component. -/
def identityComponentCartanSubalgebra (h : LieSubalgebra ℝ R.lieAlgebra) :
    LieSubalgebra ℝ (S).lieAlgebra :=
  h.map R.lieEquivToIdentityComponent.toLieHom

/-- The Lie equivalence on a Cartan and its image in the identity component. -/
def identityComponentCartanEquiv (h : LieSubalgebra ℝ R.lieAlgebra) :
    h ≃ₗ⁅ℝ⁆ R.identityComponentCartanSubalgebra h :=
  R.lieEquivToIdentityComponent.lieSubalgebraMap h

variable {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem mem_identityComponentCartanSubalgebra_iff (X : R.lieAlgebra) :
    R.lieEquivToIdentityComponent X ∈ R.identityComponentCartanSubalgebra h ↔ X ∈ h := by
  constructor
  · rintro ⟨Y, hY, he⟩
    rw [← R.lieEquivToIdentityComponent.injective he]
    exact hY
  · intro hX
    exact ⟨X, hX, rfl⟩

/-- The identified subalgebra in the identity component is a Cartan subalgebra. -/
theorem isCartanSubalgebra_identityComponentCartanSubalgebra
    (hh : R.IsCartanSubalgebra h) : (S).IsCartanSubalgebra (R.identityComponentCartanSubalgebra h) := by
  let e := R.lieEquivToIdentityComponent
  let t := R.identityComponentCartanSubalgebra h
  let : LieRing.IsNilpotent h := hh.nilpotent
  refine ⟨(R.identityComponentCartanEquiv h).symm.injective.lieAlgebra_isNilpotent, ?_⟩
  apply le_antisymm ?_ t.le_normalizer
  intro Z hZ
  obtain ⟨X, rfl⟩ := e.surjective Z
  apply (R.mem_identityComponentCartanSubalgebra_iff X).mpr
  rw [← hh.self_normalizing]
  apply (h.mem_normalizer_iff X).mpr
  intro Y hY
  apply (R.mem_identityComponentCartanSubalgebra_iff ⁅X, Y⁆).mp
  rw [e.map_lie]
  exact (t.mem_normalizer_iff (e X)).mp hZ (e Y)
    ((R.mem_identityComponentCartanSubalgebra_iff Y).mpr hY)

/-- A compact Cartan remains compact in the identity component. -/
theorem isCompactCartan_identityComponentCartanSubalgebra
    (hh : R.IsCompactCartan h) : (S).IsCompactCartan (R.identityComponentCartanSubalgebra h) := by
  refine ⟨R.isCartanSubalgebra_identityComponentCartanSubalgebra hh.1, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (S).mem_realKAlgebra.mpr (R.mem_realKAlgebra.mp (hh.2 hX))

/-- Inclusion of the compact Cartan of the identity component into the ambient
compact Cartan. -/
def identityComponentCompactCartanInclusion (h : LieSubalgebra ℝ R.lieAlgebra) :
    (S).compactCartanSubgroup (R.identityComponentCartanSubalgebra h) →*
      R.compactCartanSubgroup h where
  toFun b := ⟨b.val.val, b.val.property, by
    intro X hX
    apply Subtype.ext
    have hAd := b.property.2 (R.lieEquivToIdentityComponent X)
      ((R.mem_identityComponentCartanSubalgebra_iff X).mpr hX)
    simpa only [coe_adjoint_apply, identityComponent_toUnits, coe_lieEquivToIdentityComponent] using
      congrArg Subtype.val hAd⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_identityComponentCompactCartanInclusion :
    Continuous (R.identityComponentCompactCartanInclusion h) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem coe_exp_lieEquivToIdentityComponent (X : R.lieAlgebra) :
    ((S).exp (R.lieEquivToIdentityComponent X) : G) = R.exp X := by
  let := moduleNormedRing A
  apply R.isEmbedding.injective
  apply Units.ext
  change (((S).toUnits ((S).exp (R.lieEquivToIdentityComponent X)) : Aˣ) : A) =
    ((R.toUnits (R.exp X) : Aˣ) : A)
  rw [(S).coe_toUnits_exp, R.coe_toUnits_exp, R.coe_lieEquivToIdentityComponent]

/-- Restriction to the compact Cartan of the identity component gives an
analytically integral differential there. -/
theorem isAnalyticallyIntegral_identityComponentCartanSubalgebra {ν : h →ₗ[ℝ] ℂ}
    (hν : R.IsAnalyticallyIntegral h ν) :
    (S).IsAnalyticallyIntegral (R.identityComponentCartanSubalgebra h)
      (ν.comp (R.identityComponentCartanEquiv h).symm.toLinearEquiv.toLinearMap) := by
  let e := R.identityComponentCartanEquiv h
  obtain ⟨ξ, hξ, hDiff⟩ := hν
  refine ⟨ξ.comp (R.identityComponentCompactCartanInclusion h),
    hξ.comp R.continuous_identityComponentCompactCartanInclusion, ?_⟩
  intro X b hb
  have hExp : (R.identityComponentCompactCartanInclusion h b : G) =
      R.exp (e.symm X : R.lieAlgebra) := by
    change (b.val : G) = _
    have hX : R.lieEquivToIdentityComponent (e.symm X : R.lieAlgebra) =
        (X : (S).lieAlgebra) := congrArg Subtype.val (e.apply_symm_apply X)
    rw [hb, ← hX, R.coe_exp_lieEquivToIdentityComponent]
  exact hDiff _ _ hExp

end Langlands.RealReductive.RealReductiveGroup
