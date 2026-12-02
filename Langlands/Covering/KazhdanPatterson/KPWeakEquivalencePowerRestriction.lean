import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Representation.Clifford.TensorFactor

/-! # Weak equivalence from an intertwiner on the determinant-power subgroup -/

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

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (determinant)
open scoped commutatorElement

universe uF uA uG uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {G : Type uG} [Group G]
  [TopologicalSpace G] {r n : ℕ} (hn : (n : F) ≠ 0)
  (ι : A →* G) (p : G →* GeneralLinear r F) (hp : Continuous p)
  (hpι : ∀ a, p (ι a) = 1) (ε : FaithfulCoefficientCharacter A)
  (π π' : GenuineSmoothRep.{uA, uG, uV} ι ε)

/-- Two irreducible genuine representations with a nonzero intertwiner on the
determinant-power preimage are weakly equivalent. -/
theorem isKPWeaklyEquivalent_of_powerRestrictionIntertwining
    (hr : 0 < r) (hs : Function.Surjective p)
    (hirr : π.obj.IsIrreducible) (hirr' : π'.obj.IsIrreducible)
    (f : Representation.IntertwiningMap
      (π'.obj.representation.comp ((determinantPowerSubgroup n r F).comap p).subtype)
      (π.obj.representation.comp ((determinantPowerSubgroup n r F).comap p).subtype))
    (hf : f ≠ 0) :
    IsKPWeaklyEquivalent ι p hp hpι n hn ε π π' := by
  let q : G →* Fˣ := determinant.comp p
  let N := (determinantPowerSubgroup n r F).comap p
  let : N.Normal := inferInstanceAs (((powMonoidHom (α := Fˣ) n).range.comap q).Normal)
  let : (determinantPowerSubgroup n r F).FiniteIndex := determinantPowerSubgroup_finiteIndex n hn r
  let : N.FiniteIndex := inferInstanceAs (((determinantPowerSubgroup n r F).comap p).FiniteIndex)
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hq : Function.Surjective q := Matrix.GeneralLinearGroup.det_surjective.comp hs
  have hcomm (x y : G) : x * y * x⁻¹ * y⁻¹ ∈ N := by
    change q ⁅x, y⁆ ∈ (powMonoidHom (α := Fˣ) n).range
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    exact Subgroup.one_mem _
  obtain ⟨η, hη, t, ht⟩ := Clifford.exists_twist_intertwining_of_finiteIndex N
    π'.obj.representation π.obj.representation hcomm f hf
  have hηq : q.ker ≤ η.ker := fun g hg => hη (show q g ∈ (powMonoidHom (α := Fˣ) n).range from
    (MonoidHom.mem_ker.mp hg).symm ▸ Subgroup.one_mem _)
  let χ := q.liftOfSurjective hq ⟨η, hηq⟩
  have hχq (g : G) : χ (q g) = η g := by
    simp only [χ, MonoidHom.liftOfRightInverse_comp_apply]
  have hχ (a : Fˣ) : χ a ^ n = 1 := by
    obtain ⟨g, hg⟩ := hq (a ^ n)
    rw [← map_pow, ← hg, hχq]
    exact hη (show q g ∈ (powMonoidHom (α := Fˣ) n).range from ⟨a, hg.symm⟩)
  have hηeq : kpDeterminantCharacter p χ = η := MonoidHom.ext hχq
  have hI : (Langlands.twist η π.obj.representation).IsIrreducible :=
    (Langlands.isIrreducible_twist_iff η π.obj.representation).mpr hirr
  obtain ⟨e⟩ := FiniteRepresentation.SplitDegree.nonempty_equiv_of_ne_zero
    π'.obj.representation _ hirr' hI t ht
  have htEq : Langlands.twist η π.obj.representation =
      ((kpDeterminantTwist ι p hp hpι n hn ε χ hχ).obj π).obj.representation := by
    rw [kpDeterminantTwist_obj_representation, hηeq]
  let X := (kpDeterminantTwist ι p hp hpι n hn ε χ hχ).obj π
  let iso : π'.obj ≅ X.obj := SmoothRep.mkIso (e.trans (equivOfRepresentationEq htEq))
  exact ⟨χ, hχ, ⟨(ObjectProperty.isoMk (genuineSmoothProperty ι ε) iso).symm⟩⟩

end Langlands.KazhdanPatterson
