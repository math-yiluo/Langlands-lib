import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.ReductiveRealizationSubgroups

/-! # Harish-Chandra spaces under equivalences of linear realizations -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.RealReductive

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G]
  {H : Type w} [Group H] [TopologicalSpace H]

namespace HilbertRepresentation

/-- Pull back a jointly continuous Hilbert action along a continuous homomorphism
on the same Hilbert space. -/
abbrev comap (π : HilbertRepresentation.{w, z} H) (f : G →* H) (hf : Continuous f) :
    HilbertRepresentation.{v, z} G where
  Space := π.Space
  action := π.action.comp f
  continuous_action := π.continuous_action.comp (hf.prodMap continuous_id)

@[simp] theorem comap_action_apply (π : HilbertRepresentation.{w, z} H) (f : G →* H)
    (hf : Continuous f) (g : G) (x : π.Space) :
    (π.comap f hf).action g x = π.action (f g) x :=
  rfl

/-- A surjective pullback preserves irreducibility because the action has the same operators. -/
theorem isIrreducible_comap_iff (π : HilbertRepresentation.{w, z} H) (f : G →* H)
    (hf : Continuous f) (hSurj : Function.Surjective f) :
    (π.comap f hf).IsIrreducible ↔ π.IsIrreducible := by
  unfold IsIrreducible Archimedean.IsTopologicallyIrreducible
  refine and_congr Iff.rfl (forall_congr' fun V => forall_congr' fun _ => ?_)
  exact imp_congr (hSurj.forall (p := fun h => ∀ x ∈ V, π.action h x ∈ V)).symm Iff.rfl

end HilbertRepresentation

namespace RealReductiveGroup

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  (R : RealReductiveGroup 𝔸 G) (S : RealReductiveGroup 𝔸 H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)
  (π : HilbertRepresentation.{w, z} H)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem continuous_equiv_toMonoidHom : Continuous (e.toMonoidHom : G → H) :=
  e.continuous

local notation "πₑ" => π.comap e.toMonoidHom (continuous_equiv_toMonoidHom e)
local notation "l" => R.lieAlgEquivOfToUnitsEquiv e S he

include he

private theorem lieDifferenceQuotient_comap (X : R.lieAlgebra) (x : π.Space) (t : ℝ) :
    t⁻¹ • ((πₑ).action (R.exp (t • X)) x - x) =
      t⁻¹ • (π.action (S.exp (t • l X)) x - x) := by
  change t⁻¹ • (π.action (e (R.exp (t • X))) x - x) = _
  rw [← R.exp_lieAlgEquivOfToUnitsEquiv e S he, map_smul]

theorem lieDerivativeFrechet_comap (X : R.lieAlgebra) (x : π.Space) :
    lieDerivativeFrechet R (πₑ).toFrechet X x = lieDerivativeFrechet S π.toFrechet (l X) x := by
  unfold lieDerivativeFrechet
  congr 1
  exact funext (R.lieDifferenceQuotient_comap S e he π X x)

theorem hasLieDerivativeFrechet_comap_iff (X : R.lieAlgebra) (x y : π.Space) :
    HasLieDerivativeFrechet R (πₑ).toFrechet X x y ↔
      HasLieDerivativeFrechet S π.toFrechet (l X) x y := by
  exact Iff.of_eq (congrArg (fun q : ℝ → π.Space => Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 y))
    (funext (R.lieDifferenceQuotient_comap S e he π X x)))

theorem iteratedLieDerivativeFrechet_comap (Xs : List R.lieAlgebra) (x : π.Space) :
    iteratedLieDerivativeFrechet R (πₑ).toFrechet Xs x =
      iteratedLieDerivativeFrechet S π.toFrechet (Xs.map l) x := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
      change lieDerivativeFrechet R (πₑ).toFrechet X
        (iteratedLieDerivativeFrechet R (πₑ).toFrechet Xs x) =
          lieDerivativeFrechet S π.toFrechet (l X)
            (iteratedLieDerivativeFrechet S π.toFrechet (Xs.map l) x)
      exact (R.lieDerivativeFrechet_comap S e he π X _).trans
        (congrArg (lieDerivativeFrechet S π.toFrechet (l X)) ih)

/-- Smoothness is preserved by pullback because the exponential curves correspond
and every Lie direction and every group element come from the equivalence. -/
theorem smoothVectorsFrechet_comap :
    smoothVectorsFrechet R (πₑ).toFrechet = smoothVectorsFrechet S π.toFrechet := by
  ext x
  have hcont (y : π.Space) :
      (Continuous fun g : G => (πₑ).action g y) ↔ Continuous fun h : H => π.action h y := by
    change (Continuous fun g : G => π.action (e g) y) ↔ Continuous fun h : H => π.action h y
    constructor
    · intro h
      have h' := h.comp (show Continuous (e.symm : H → G) from e.symm.continuous)
      simpa only [Function.comp_def, e.apply_symm_apply] using h'
    · exact fun h => h.comp e.continuous
  have hwords : Function.Surjective (List.map (l : R.lieAlgebra → S.lieAlgebra)) :=
    List.map_surjective_iff.mpr (l).surjective
  let Q (Ys : List S.lieAlgebra) : Prop :=
    (∀ Y : S.lieAlgebra, HasLieDerivativeFrechet S π.toFrechet Y
      (iteratedLieDerivativeFrechet S π.toFrechet Ys x)
      (iteratedLieDerivativeFrechet S π.toFrechet (Y :: Ys) x)) ∧
      Continuous fun h : H => π.action h (iteratedLieDerivativeFrechet S π.toFrechet Ys x)
  change (∀ Xs : List R.lieAlgebra,
    (∀ X : R.lieAlgebra, HasLieDerivativeFrechet R (πₑ).toFrechet X
      (iteratedLieDerivativeFrechet R (πₑ).toFrechet Xs x)
      (iteratedLieDerivativeFrechet R (πₑ).toFrechet (X :: Xs) x)) ∧
      Continuous fun g : G => (πₑ).action g
        (iteratedLieDerivativeFrechet R (πₑ).toFrechet Xs x)) ↔ ∀ Ys, Q Ys
  refine (forall_congr' fun Xs => ?_).trans (hwords.forall (p := Q)).symm
  unfold Q
  have hXs := R.iteratedLieDerivativeFrechet_comap S e he π Xs x
  refine and_congr ?_ ((hcont _).trans (Iff.of_eq (congrArg
    (fun y : π.Space => Continuous fun h : H => π.action h y) hXs)))
  refine (forall_congr' fun X => (R.hasLieDerivativeFrechet_comap_iff S e he π X _ _).trans
    (Iff.of_eq (congrArg₂ (HasLieDerivativeFrechet S π.toFrechet (l X)) hXs
      (R.iteratedLieDerivativeFrechet_comap S e he π (X :: Xs) x)))).trans ?_
  exact ((l).surjective.forall (p := fun Y => HasLieDerivativeFrechet S π.toFrechet Y
    (iteratedLieDerivativeFrechet S π.toFrechet (Xs.map l) x)
    (iteratedLieDerivativeFrechet S π.toFrechet (Y :: Xs.map l) x))).symm

variable (hD : R.dagger = S.dagger)

include hD

/-- A compatible equivalence preserves the compact orbit span of each vector. -/
theorem kFiniteVectors_comap :
    Archimedean.kFiniteVectors (πₑ).toFrechet.linearRepresentation R.maximalCompact =
      Archimedean.kFiniteVectors π.toFrechet.linearRepresentation S.maximalCompact := by
  ext x : 1
  let k := R.maximalCompactEquivOfToUnitsEquiv e S he hD
  have hrange :
      (Set.range fun a : R.maximalCompact => (πₑ).action (a : G) x) =
        Set.range fun b : S.maximalCompact => π.action (b : H) x := by
    change (Set.range fun a : R.maximalCompact => π.action ((k a : S.maximalCompact) : H) x) = _
    exact k.surjective.range_comp (fun b : S.maximalCompact => π.action (b : H) x)
  change FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun a : R.maximalCompact => (πₑ).action (a : G) x)) ↔
      FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun b : S.maximalCompact => π.action (b : H) x))
  rw [hrange]

/-- The two equivalent realizations give the same smooth compact-finite subspace. -/
theorem harishChandraSpace_comap :
    harishChandraSpace R (πₑ).toFrechet = harishChandraSpace S π.toFrechet := by
  rw [harishChandraSpace, harishChandraSpace, R.smoothVectorsFrechet_comap S e he π,
    R.kFiniteVectors_comap S e he π hD]
  rfl

end RealReductiveGroup

end Langlands.RealReductive
