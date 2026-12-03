import Langlands.Representation.Clifford.Twist
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Clifford.TensorFactor

/-!
# Character twists and transfer of constituents across a normal subgroup of finite index

Clifford theory for a normal subgroup of finite index, without any finiteness of dimension.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uV uW

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (N : Subgroup G) (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- The orbit span of an intertwiner between the restrictions of two representations. -/
def restrictedIntertwinerOrbit (f : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) :
    Subrepresentation (linHom ρ σ) :=
  FiniteVectors.orbitSubrepresentation (linHom ρ σ) f.toLinearMap

variable [N.Normal] [N.FiniteIndex]

/-- A nonzero restriction intertwiner for a finite-index normal subgroup with abelian quotient
gives a nonzero intertwiner into a character twist. The orbit of the restriction intertwiner
spans a finite-dimensional space on which the quotient acts. -/
theorem exists_twist_intertwining_of_finiteIndex
    (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N)
    (f : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) (hf : f ≠ 0) :
    ∃ χ : G →* ℂˣ, N ≤ χ.ker ∧ ∃ t : ρ.IntertwiningMap (Langlands.twist χ σ), t ≠ 0 := by
  let U := restrictedIntertwinerOrbit N ρ σ f
  let A := U.toRepresentation
  have hfix (n : G) (hn : n ∈ N) : linHom ρ σ n f.toLinearMap = f.toLinearMap := by
    apply LinearMap.ext
    intro v
    change σ n (f (ρ n⁻¹ v)) = f v
    have h := f.isIntertwining _ _ (⟨n, hn⟩ : N) (ρ n⁻¹ v)
    change f (ρ n (ρ n⁻¹ v)) = σ n (f (ρ n⁻¹ v)) at h
    rw [Representation.self_inv_apply] at h
    exact h.symm
  let : FiniteDimensional ℂ U.toSubmodule := finiteDimensional_orbitSpan_of_fixed _ N hfix
  let z : U.toSubmodule := ⟨f.toLinearMap, FiniteVectors.self_mem_orbitSpan _ _⟩
  have hz : z ≠ 0 := fun h => hf (IntertwiningMap.ext (congrArg Subtype.val h))
  let : Nontrivial U.toSubmodule := ⟨⟨z, 0, hz⟩⟩
  have hN (n : N) : A n = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact apply_eq_of_mem_orbitSpan _ N hfix v.property n.property
  have hA (x y : G) : A x * A y = A y * A x := by
    rw [← map_mul, ← map_mul, show x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) by group,
      map_mul, hN ⟨_, hcomm x y⟩, one_mul]
  obtain ⟨v, hv, heigen⟩ := exists_common_eigenvector (Set.range A) (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hA x y)
  have hline (g : G) : g ∈ CyclicRestriction.eigenlineStabilizer A v := by
    obtain ⟨a, ha⟩ := heigen (A g) ⟨g, rfl⟩
    have ha₀ : a ≠ 0 := by
      rintro rfl
      exact hv (by simpa using congrArg (A g⁻¹) ha)
    exact ⟨Units.mk0 a ha₀, ha⟩
  let χ := CyclicRestriction.eigenlineCharacter hv hline
  have hχ := CyclicRestriction.eigenlineCharacter_apply_smul hv hline
  refine ⟨χ⁻¹, ?_, ?_⟩
  · intro n hn
    have h := hχ n
    rw [hN ⟨n, hn⟩, Module.End.one_apply] at h
    have hχn : χ n = 1 :=
      CyclicRestriction.eigenline_scalar_unique v hv (h.symm.trans (one_smul ℂ v).symm)
    change χ⁻¹ n = 1
    rw [MonoidHom.inv_apply, hχn, inv_one]
  · let t : ρ.IntertwiningMap (Langlands.twist χ⁻¹ σ) :=
      { toLinearMap := v.val
        isIntertwining' := fun g => by
          apply LinearMap.ext
          intro w
          have h := congrArg (fun a : U.toSubmodule => a.val (ρ g w)) (hχ g)
          change σ g (v.val (ρ g⁻¹ (ρ g w))) = (χ g : ℂ) • v.val (ρ g w) at h
          rw [Representation.inv_self_apply] at h
          change v.val (ρ g w) = (χ⁻¹ g : ℂˣ) • σ g (v.val w)
          rw [h, MonoidHom.inv_apply]
          simp only [Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_smul] }
    refine ⟨t, fun ht => hv ?_⟩
    apply Subtype.ext
    exact congrArg IntertwiningMap.toLinearMap ht

end Langlands.Clifford

namespace Langlands.Clifford

open Representation

universe uG uΓ uV uW uX uY

section TwistFiniteIndex

variable {H : Type uG} [Group H] (N : Subgroup H) [N.Normal] [N.FiniteIndex]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W] {V : Type uV} [AddCommGroup V] [Module ℂ V]

omit [N.Normal] [N.FiniteIndex] in
/-- An intertwiner of the restrictions to `N` is fixed by the elements of `N` acting on
linear maps. -/
theorem linHom_apply_intertwining (β : Representation ℂ H W) (τ : Representation ℂ H V)
    (P : IntertwiningMap (β.comp N.subtype) (τ.comp N.subtype)) (n : N) :
    linHom β τ n P.toLinearMap = P.toLinearMap := by
  apply LinearMap.ext
  intro w
  change τ n (P (β (n⁻¹ : H) w)) = P w
  have h := Representation.IntertwiningMap.isIntertwining _ _ P n (β (n⁻¹ : H) w)
  change P (β (n : H) (β (n⁻¹ : H) w)) = τ n (P (β (n⁻¹ : H) w)) at h
  rw [← h, ← Module.End.mul_apply, ← map_mul]
  simp

/-- The translates of an intertwiner of the restrictions to a normal subgroup of finite index
span a finite-dimensional subrepresentation of the representation on linear maps, on which the
subgroup acts trivially. -/
def intertwinerOrbitSpan (β : Representation ℂ H W) (τ : Representation ℂ H V)
    (P : IntertwiningMap (β.comp N.subtype) (τ.comp N.subtype)) :
    Subrepresentation (linHom β τ) where
  toSubmodule := Submodule.span ℂ (Set.range fun q : H ⧸ N => linHom β τ q.out P.toLinearMap)
  apply_mem_toSubmodule y f hf := by
    have key : ∀ x : H, linHom β τ x P.toLinearMap =
        linHom β τ (QuotientGroup.mk x : H ⧸ N).out P.toLinearMap := by
      intro x
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N x
      rw [hh, map_mul, Module.End.mul_apply, linHom_apply_intertwining N β τ P h]
    have hle : Submodule.span ℂ (Set.range fun q : H ⧸ N => linHom β τ q.out P.toLinearMap) ≤
        (Submodule.span ℂ (Set.range fun q : H ⧸ N => linHom β τ q.out P.toLinearMap)).comap
          (linHom β τ y) := by
      rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      dsimp only
      rw [← Module.End.mul_apply, ← map_mul, key]
      exact Submodule.subset_span ⟨_, rfl⟩
    exact hle hf

omit [N.Normal] in
theorem finiteDimensional_intertwinerOrbitSpan (β : Representation ℂ H W)
    (τ : Representation ℂ H V)
    (P : IntertwiningMap (β.comp N.subtype) (τ.comp N.subtype)) :
    FiniteDimensional ℂ ↥(intertwinerOrbitSpan N β τ P).toSubmodule := by
  change FiniteDimensional ℂ ↥(Submodule.span ℂ
    (Set.range fun q : H ⧸ N => linHom β τ q.out P.toLinearMap))
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

omit [N.FiniteIndex] in
theorem linHom_apply_of_mem_intertwinerOrbitSpan (β : Representation ℂ H W)
    (τ : Representation ℂ H V)
    (P : IntertwiningMap (β.comp N.subtype) (τ.comp N.subtype)) (n : N)
    {f : W →ₗ[ℂ] V} (hf : f ∈ (intertwinerOrbitSpan N β τ P).toSubmodule) :
    linHom β τ n f = f := by
  have hle : (intertwinerOrbitSpan N β τ P).toSubmodule ≤
      Representation.invariants ((linHom β τ).comp N.subtype) := by
    change Submodule.span ℂ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    intro m
    change linHom β τ m (linHom β τ q.out P.toLinearMap) = linHom β τ q.out P.toLinearMap
    rw [← Module.End.mul_apply, ← map_mul,
      show (m : H) * q.out = q.out * (q.out⁻¹ * m * q.out) by group, map_mul,
      Module.End.mul_apply,
      linHom_apply_intertwining N β τ P ⟨_, Subgroup.Normal.conj_mem' ‹N.Normal› (m : H) m.2 q.out⟩]
  exact hle hf n

/-- If every commutator of `H` lies in a normal subgroup `N` of finite index, two irreducible
representations of `H` whose restrictions to `N` admit a nonzero intertwiner differ by a
character trivial on `N`. No finiteness of dimension is assumed. -/
theorem exists_twist_equiv_of_finiteIndex (hcomm : ∀ x y : H, x * y * x⁻¹ * y⁻¹ ∈ N)
    (β : Representation ℂ H W) (τ : Representation ℂ H V)
    (hβ : β.IsIrreducible) (hτ : τ.IsIrreducible)
    (P : IntertwiningMap (β.comp N.subtype) (τ.comp N.subtype)) (hP : P ≠ 0) :
    ∃ χ : H →* ℂˣ, N ≤ χ.ker ∧ Nonempty (β.Equiv (Langlands.twist χ τ)) := by
  obtain ⟨χ, hχ, T, hT⟩ := exists_twist_intertwining_of_finiteIndex N β τ hcomm P hP
  refine ⟨χ, hχ, ?_⟩
  have : β.IsIrreducible := hβ
  have : (Langlands.twist χ τ).IsIrreducible := (Langlands.isIrreducible_twist_iff χ τ).mpr hτ
  exact ⟨T.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT)⟩

end TwistFiniteIndex

end Langlands.Clifford
