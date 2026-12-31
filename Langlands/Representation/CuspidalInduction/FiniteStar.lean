import Langlands.Representation.CuspidalInduction.SignRank

/-! Local finiteness uses only the vanishing tests at the center,
and compact families acting on points with open stabilizer. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology

theorem finite_star {V P T : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x : P)
    (fin : {f | f ∈ Ψ ∧ |f x| ≤ 0}.Finite) (c : P → T)
    (same : ∀ y z, facetRel Ψ y z → c y = c z) :
    (c '' {y | x ∈ facetClosure Ψ y}).Finite := by
  let S := {f | f ∈ Ψ ∧ |f x| ≤ 0}
  let _ : Finite S := fin
  let I := c '' {y | x ∈ facetClosure Ψ y}
  let u : I → P := fun i => i.property.choose
  have hu (i : I) : x ∈ facetClosure Ψ (u i) ∧ c (u i) = i.val := i.property.choose_spec
  let sig : I → S → SignType := fun i f => SignType.sign (f.val (u i))
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective sig
  intro i j eq
  apply Subtype.ext
  rw [← (hu i).2,← (hu j).2]
  apply same
  intro f hf
  by_cases e : SignType.sign (f x) = 0
  · exact congrFun eq ⟨f,hf,by rw [sign_eq_zero_iff.mp e,abs_zero]⟩
  exact (((hu i).1 f hf).resolve_left e).symm.trans (((hu j).1 f hf).resolve_left e)

theorem compact_orbit {G T : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G T] {S : Set G} (hc : IsCompact S) (p : T)
    (op : IsOpen (MulAction.stabilizer G p : Set G)) :
    ((fun g => g • p) '' S).Finite := by
  let _ : TopologicalSpace T := ⊥
  let _ : DiscreteTopology T := ⟨rfl⟩
  suffices h : Continuous (fun g : G => g • p) from (hc.image h).finite_of_discrete
  apply continuous_iff_continuousAt.mpr
  intro g
  have t : Tendsto (fun a : G => g⁻¹ * a) (𝓝 g) (𝓝 1) := by
    have c : Continuous (fun a : G => g⁻¹ * a) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using c.tendsto g
  apply tendsto_const_nhds.congr'
  filter_upwards [t.eventually (op.mem_nhds (MulAction.stabilizer G p).one_mem)] with a ha
  have e := MulAction.mem_stabilizer_iff.mp ha
  rw [mul_smul,inv_smul_eq_iff] at e
  exact e.symm

theorem locally_finite {T : Type*} [TopologicalSpace T] (c : T → Set T)
    (same : ∀ p q, q ∈ c p → c q = c p)
    (fin : ∀ p, ∃ U ∈ 𝓝 p, (c '' U).Finite) :
    LocallyFinite (fun i : Set.range c => i.val) := by
  intro p
  obtain ⟨U,hu,hf⟩ := fin p
  refine ⟨U,hu,(hf.preimage (Subtype.val_injective.injOn
    (f := (Subtype.val : Set.range c → Set T)))).subset ?_⟩
  rintro ⟨_,q,rfl⟩ ⟨x,hx,hU⟩
  exact ⟨x,hU,same q x hx⟩

end CuspidalInduction.CutSpace
