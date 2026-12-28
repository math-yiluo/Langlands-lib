import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointWeights

/-! # Compactness of the adjoint constituents of a bounded parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot
open CentralBlocks LiftScalar ClassicalMatrix Set
open scoped _root_.Matrix Classical

variable {k : Kind} {n : ℕ} {L : Levi k n} {t : Twist} {G : Type} [Group G]
  [TopologicalSpace G] {η : G →ₜ* ℂˣ}

omit [TopologicalSpace G] in
/-- Recover each endomorphism from finitely many vectors in a larger space. -/
private theorem compact_of_orbits {W : Type} [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [T2Space W] [IsModuleTopology ℂ W] [FiniteDimensional ℂ W]
    {A : FiniteRepresentation.{0,0,0} ℂ G} (f : A →ₗ[ℂ] W) (hf : Function.Injective f)
    (h : ∀ x, IsCompact (closure (range fun g => f (A.representation g x)))) :
    A.HasRelativelyCompactImage := by
  let b := Module.finBasis ℂ A
  let ι := Fin (Module.finrank ℂ A)
  let e : Module.End ℂ A →ₗ[ℂ] (ι → W) :=
    LinearMap.pi fun i => f.comp (LinearMap.applyₗ (b i))
  have hi : Function.Injective e := fun p q hpq => b.ext fun i => hf (congrFun hpq i)
  obtain ⟨u, hu⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let _ : TopologicalSpace (Module.End ℂ A) := moduleTopology ℂ (Module.End ℂ A)
  have : IsModuleTopology ℂ (Module.End ℂ A) := ⟨rfl⟩
  have : ContinuousAdd (Module.End ℂ A) := IsModuleTopology.toContinuousAdd ℂ _
  have : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℂ _
  have : T2Space (Module.End ℂ A) :=
    T2Space.of_injective_continuous hi (IsModuleTopology.continuous_of_linearMap e)
  have hK := (isCompact_univ_pi fun i : ι => h (b i)).image
    (IsModuleTopology.continuous_of_linearMap u)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨g, rfl⟩
  exact ⟨e (A.representation g), fun i _ => subset_closure ⟨g, rfl⟩,
    DFunLike.congr_fun hu (A.representation g)⟩

variable (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η)

private theorem compact_adjoint_orbit (hφ : φ.Bounded) (X : Mat (size k n)) :
    IsCompact (closure (range fun g => adjoint φ g X)) := by
  let F (Y : Mat (size k n)) (a : GL (Fin (size k n)) ℂ) := a.val * Y * a⁻¹.val
  have hc (Y) : Continuous (F Y) :=
    (Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_coe_inv
  have hu := (IsCompact.image hφ (hc X)).union (IsCompact.image hφ (hc (twistLie t X)))
  refine hu.of_isClosed_subset isClosed_closure (closure_minimal ?_ hu.isClosed)
  rintro _ ⟨g, rfl⟩
  dsimp only [adjoint]
  split
  · exact Or.inl ⟨φ.toFun g, subset_closure ⟨g, rfl⟩, rfl⟩
  · exact Or.inr ⟨φ.toFun g, subset_closure ⟨g, rfl⟩, rfl⟩

/-- Read one adjoint weight space in the ambient matrix algebra. -/
def constituentRead (β : Weight n) :
    (constituent hη ht φ β).toFiniteRepresentation →ₗ[ℂ] Mat (size k n) :=
  let E := fibre (A := adjointPair hη ht φ) L (adjointRead hη ht φ) (weight k n) β
  (adjointRead hη ht φ).comp E.subtype

theorem constituentRead_injective (β : Weight n) : Function.Injective (constituentRead hη ht φ β) :=
  (adjointPair_adjoint hη ht φ).injective.comp Subtype.val_injective

theorem constituent_compact (hφ : φ.Bounded) (β : Weight n) :
    (constituent hη ht φ β).toFiniteRepresentation.HasRelativelyCompactImage := by
  have : IsModuleTopology ℂ (Mat (size k n)) :=
    inferInstanceAs (IsModuleTopology ℂ (Fin (size k n) → Fin (size k n) → ℂ))
  exact compact_of_orbits _ (constituentRead_injective hη ht φ β) fun x =>
    compact_adjoint_orbit φ hφ (constituentRead hη ht φ β x)

theorem Parameter.toClassical_compact (hL : L.Standard) (hφ : φ.Bounded)
    (P : Path (Weight n)) (hP : P.P₁ ⊆ positiveWeights L) (w : G) (β : Weight n) :
    ((φ.toClassical hL ht hη P hP w).V β).val.HasRelativelyCompactImage :=
  constituent_compact hη ht φ hφ β

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
