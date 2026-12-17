import Langlands.Ngo.Counting.PointCharacter
import Langlands.Ngo.Counting.LoopNormProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.GaloisCohomology.FiniteField.TwistEvaluationProof
import Langlands.Cohomology.Profinite.Cup.Basic

/-! # Lifting characters of continuous cohomology to geometric components -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.ProfiniteCohomology Langlands.GroupTheory

universe u v

/-- A Frobenius-invariant character factors through the group of twisted classes. -/
private theorem factorInvariant {P D : Type*} [CommGroup P] [CommGroup D]
    (σ : P ≃* P) (f : P →* D) (hf : ∀ p, f (σ p) = f p) :
    ∃ φ : TwistCoinvariants σ →* D, ∀ p, f p = φ (twistClass σ p) := by
  have hker : (twistChange σ).range ≤ f.ker := by
    rintro _ ⟨p, rfl⟩
    change f (p * (σ p)⁻¹) = 1
    rw [map_mul, map_inv, hf, mul_inv_cancel]
  exact ⟨QuotientGroup.lift _ f hker, fun _ => rfl⟩

private theorem finitePullback {B C D : Type*} [CommGroup B] [CommGroup C] [CommGroup D]
    (q : B →* C) (φ : C →* D) (ho : IsOfFinOrder φ) (hf : Finite φ.range) :
    IsOfFinOrder (φ.comp q) ∧ Finite (φ.comp q).range := by
  refine ⟨(MonoidHom.compHom' (P := D) q).isOfFinOrder ho, ?_⟩
  exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp hf).subset (Set.range_comp_subset_range q φ))

private theorem pointClass_surjective (k : Type u) [Field k]
    (G : CommGroupScheme (Spec (.of k))) [IsSmoothRep (pointModule k G)] :
    Function.Surjective (pointClass k G) := by
  intro x
  obtain ⟨z, hz⟩ := cohomologyπ_surjective (pointModule k G) 1 x.toAdd
  exact ⟨z, congrArg Multiplicative.ofAdd hz⟩

/-- Characters of continuous first cohomology lift to invariant component characters.
In finite type the lift is unique, and restriction to cohomology is always unique. -/
theorem pointCharacter : PointCharacterStatement.{u,v} := by
  intro k _ _ G _ _
  let c := componentProjection k G
  let frob := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  let σ := MulDistribMulAction.toMulEquiv (geometricPoints k G) frob
  obtain ⟨_, hs, _, hLang, _⟩ := neutralPoint k G
  let : IsSmoothRep (pointModule k G) := hs
  obtain ⟨hc, hfin, _, ρ, _, hρ, _⟩ := pointComponents k G
  obtain ⟨⟨a, ha⟩, _, ht, _⟩ := coinvariantExtension.{u,u,v} (geometricPoints k G)
    (componentGroup k G) σ (ρ frob) c hc (hρ frob) hLang
  let q := a.symm.toMonoidHom.comp (twistClass (ρ frob))
  have hq (p : geometricPoints k G) : q (c p) = twistClass σ p :=
    (a.symm_apply_eq).mpr (ha p).symm
  obtain ⟨e, he, hext⟩ := twistEvaluation.{u,u,v} k (geometricPoints k G)
  change ∀ z : pointCocycles k G, (e (pointClass k G z)).val =
    twistClass σ (cocycleValue k G z frob) at he
  refine ⟨hs, Finite.of_injective e e.injective, ?_⟩
  intro D _
  -- The cocycle formula determines the restriction to every torsion class.
  have restrict {κ : pointH1 k G →* D} {χ : componentGroup k G →* D}
      (h : IsComponentLift k G κ χ) (φ : TwistCoinvariants σ →* D)
      (hφ : ∀ p, χ (c p) = φ (twistClass σ p)) (x : pointH1 k G) :
      φ (e x).val = κ x := by
    obtain ⟨z, rfl⟩ := pointClass_surjective k G x
    rw [he, ← hφ]
    exact h.2 z
  constructor
  · intro κ
    obtain ⟨φ, ho, hf, hφ⟩ := hext (componentGroup k G) (ρ frob) c hc (hρ frob) hLang D κ
    have hlift : IsComponentLift k G κ (φ.comp q) := by
      constructor
      · intro p
        change φ (q (c (σ p))) = φ (q (c p))
        rw [hq, hq, twistClass_apply]
      · intro z
        change φ (q (c (cocycleValue k G z frob))) = κ (pointClass k G z)
        rw [hq, ← he, hφ]
    refine ⟨⟨φ.comp q, hlift, finitePullback q φ ho hf⟩, fun hqc => ⟨φ.comp q, hlift, ?_⟩⟩
    intro χ hχ
    obtain ⟨ψ, hψ⟩ := factorInvariant σ (χ.comp c) hχ.1
    change ∀ p, χ (c p) = ψ (twistClass σ p) at hψ
    let : Finite (componentGroup k G) := hfin hqc
    apply MonoidHom.ext
    intro b
    obtain ⟨p, rfl⟩ := hc b
    have htp : twistClass σ p ∈ CommGroup.torsion (TwistCoinvariants σ) := by
      rw [← hq]
      exact q.isOfFinOrder (isOfFinOrder_of_finite _)
    obtain ⟨x, hx⟩ := e.surjective ⟨_, htp⟩
    have hx' : (e x).val = twistClass σ p := congrArg Subtype.val hx
    change χ (c p) = φ (q (c p))
    rw [hψ, hq, ← hx', restrict hχ ψ hψ, hφ]
  · intro χ hχ
    obtain ⟨φ, hφ⟩ := factorInvariant σ (χ.comp c) hχ
    change ∀ p, χ (c p) = φ (twistClass σ p) at hφ
    let κ := φ.comp ((CommGroup.torsion (TwistCoinvariants σ)).subtype.comp e.toMonoidHom)
    refine ⟨κ, ⟨hχ, ?_⟩, fun κ' hκ' => MonoidHom.ext fun x => (restrict hκ' φ hφ x).symm⟩
    intro z
    change χ (c (cocycleValue k G z frob)) = φ (e (pointClass k G z)).val
    rw [hφ, he]

end Langlands.Ngo.Counting
