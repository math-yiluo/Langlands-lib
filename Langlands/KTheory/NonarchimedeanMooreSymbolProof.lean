import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.KTheory.HilbertNormResidueSteinbergProof
import Langlands.KTheory.HilbertNormResidueSurjectivityProof
import Langlands.KTheory.LocalRootsOfUnityProof
import Langlands.KTheory.MooreSymbol.Factorization
import Langlands.KTheory.NonarchimedeanMooreSymbolStatement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Proof of Moore's theorem for a nonarchimedean local field

Every jointly continuous Steinberg symbol factors through the arithmetic Hilbert symbol of order
`n = |μ(F)|` by `Langlands.KTheory.MooreSymbol.exists_hom_comp_of_continuous`, applied with the
Hilbert symbol as the comparison symbol. Surjectivity of the Hilbert symbol at a uniformizer gives
uniqueness of the factor homomorphism. A homomorphism from a finite cyclic group to itself acts by
a unique power with exponent less than the group order.
-/

namespace Langlands.KTheory

open Langlands.ClassFieldTheory.Local

universe u v

private theorem cyclic_endomorphism_powers {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (f : G →* G) : ∃! k : ℕ, k < Nat.card G ∧ ∀ z : G, f z = z ^ k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have horder : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_iff_mem_zpowers.mpr (hg (f g)))
  let k := j % orderOf g
  have hk : k < Nat.card G := horder ▸ Nat.mod_lt j (orderOf_pos g)
  have hfk : f g = g ^ k := hj.symm.trans (pow_mod_orderOf g j).symm
  have hf : f = powMonoidHom k :=
    (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr hfk
  refine ⟨k, ⟨hk, DFunLike.congr_fun hf⟩, fun l hl => ?_⟩
  have he := pow_inj_mod.mp ((hl.2 g).symm.trans hfk)
  rw [horder, Nat.mod_eq_of_lt hl.1, Nat.mod_eq_of_lt hk] at he
  exact he

/-- The arithmetic Hilbert norm-residue symbol as a Steinberg symbol. -/
private noncomputable def hilbertSteinbergSymbol {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) : SteinbergSymbol F (rootsOfUnity n F) where
  toFun := hilbertNormResidue hζ
  map_mul_left' a b c := DFunLike.congr_fun ((hilbertNormResiduePairing hζ).map_mul a b) c
  map_mul_right' a b c := (hilbertNormResiduePairing hζ a).map_mul b c
  steinberg' := hilbertNormResidue_steinberg hζ

/-- Every continuous Steinberg symbol factors through the arithmetic Hilbert symbol of order
`n = |μ(F)|`. -/
private theorem exists_hom_comp_hilbertNormResidue (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero (Nat.card (CommGroup.torsion Fˣ))]
    (hζ : (primitiveRoots (Nat.card (CommGroup.torsion Fˣ)) F).Nonempty)
    (A : Type v) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (s : SteinbergSymbol F A) (hs : Continuous fun p : Fˣ × Fˣ => s p.1 p.2) :
    ∃ f : rootsOfUnity (Nat.card (CommGroup.torsion Fˣ)) F →* A,
      ∀ a b : Fˣ, s a b = f (hilbertNormResidue hζ a b) := by
  set n := Nat.card (CommGroup.torsion Fˣ) with hn_def
  obtain ⟨-, -, hroots⟩ := localRootsOfUnity F
  obtain ⟨ζ, hζmem⟩ := id hζ
  have hprim : IsPrimitiveRoot ζ n := (mem_primitiveRoots (NeZero.pos n)).mp hζmem
  have hξ := hprim.isUnit_unit (NeZero.ne n)
  have htors : ∀ x : Fˣ, IsOfFinOrder x → x ^ n = 1 := by
    intro x hx
    have hx' : x ∈ rootsOfUnity n F := by
      rw [hroots]
      exact (CommGroup.mem_torsion x).mpr hx
    exact (mem_rootsOfUnity n x).mp hx'
  have hcard : Nat.card (rootsOfUnity n F) = n :=
    card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mpr ⟨ζ, hprim⟩
  have hsurj : Function.Surjective fun a : Fˣ =>
      hilbertSteinbergSymbol hζ a (localUniformizer F) :=
    hilbertNormResidueSurjectivity F n hζ (localUniformizer F)
      (normalizedUnitOrder_localUniformizer F)
  exact MooreSymbol.exists_hom_comp_of_continuous (NeZero.pos n) hξ htors hcard
    (hilbertSteinbergSymbol hζ) hsurj s hs

/-- **Moore's theorem** for a nonarchimedean local field. -/
theorem nonarchimedeanMooreSymbol : NonarchimedeanMooreSymbolStatement.{u, v} := by
  intro F _ _ _ _
  let n := Nat.card (CommGroup.torsion Fˣ)
  obtain ⟨hn, hprim, hroots⟩ := localRootsOfUnity F
  refine ⟨hn, hprim, hroots, ?_⟩
  intro _ hζ
  let e : rootsOfUnity n F ≃* CommGroup.torsion Fˣ := MulEquiv.subgroupCongr hroots
  let π := localUniformizer F
  have hsurj : Function.Surjective (fun a : Fˣ => hilbertNormResidue hζ a π) :=
    hilbertNormResidueSurjectivity F n hζ π (normalizedUnitOrder_localUniformizer F)
  constructor
  · intro A _ _ _ _ _ _ s hs
    obtain ⟨f, hf⟩ := exists_hom_comp_hilbertNormResidue F hζ A s hs
    change ∃! g : CommGroup.torsion Fˣ →* A,
      ∀ a b : Fˣ, s a b = g (e (hilbertNormResidue hζ a b))
    let g := f.comp e.symm.toMonoidHom
    have hg (a b : Fˣ) : s a b = g (e (hilbertNormResidue hζ a b)) := by
      simpa [g] using hf a b
    refine ⟨g, hg, fun g' hg' => ?_⟩
    ext z
    obtain ⟨a, ha⟩ := hsurj (e.symm z)
    have heq := (congrArg e ha).trans (e.apply_symm_apply z)
    rw [← heq, ← hg' a π, hg a π]
  · intro s hs
    obtain ⟨f, hf⟩ := exists_hom_comp_hilbertNormResidue F hζ (rootsOfUnity n F) s hs
    obtain ⟨ζ, hζ⟩ := hζ
    have hcard : Nat.card (rootsOfUnity n F) = n :=
      card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mpr
        ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mp hζ⟩
    obtain ⟨k, hk, huniq⟩ := cyclic_endomorphism_powers f
    rw [hcard] at hk
    refine ⟨k, ⟨hk.1, fun a b => (hf a b).trans (hk.2 _)⟩, fun j hj => ?_⟩
    refine huniq j ⟨hcard.symm ▸ hj.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj z
    exact (hf a π).symm.trans (hj.2 a π)

end Langlands.KTheory
