import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Representation.Clifford.FiniteIndexTwist

/-! # Weak equivalence from an intertwiner on the determinant-power subgroup -/

noncomputable section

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
